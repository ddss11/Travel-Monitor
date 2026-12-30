#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Мониторинг путешествий: дешёвые перелёты туда-обратно из MCO / MIA.

Запускается по расписанию около 9:00 America/New_York, собирает свежие
предложения за последние 24 часа, проверяет цену вживую через Google Flights
(если доступен пакет fast-flights) или на странице источника, отбрасывает
неактуальное и пишет в state/travel.json только то, что прошло фильтр.

Ничего не бронирует и не оплачивает.
"""

import base64
import gzip
import html
import http.cookiejar
import json
import os
import re
import shutil
import signal
import socket
import struct
import subprocess
import tempfile
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import date, datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from html.parser import HTMLParser

try:
    from zoneinfo import ZoneInfo

    TZ = ZoneInfo("America/New_York")
except Exception:  # на случай, если в системе нет tzdata
    TZ = timezone(timedelta(hours=-5))

# --------------------------------------------------------------------------
# Настройки
# --------------------------------------------------------------------------

DEFAULT_THRESHOLDS = {
    "us": 150,
    "caribbean_latam": 250,
    "europe": 450,
}

# Максимальные цены, которые вообще сохраняем в спейс (чтобы пороги в интерфейсе
# можно было поднимать без перезапуска скана). В отчёт попадает только то, что
# проходит DEFAULT_THRESHOLDS, либо mistake/error fare.
MAX_CAPS = {
    "us": 320,
    "caribbean_latam": 560,
    "europe": 1000,
}

MISTAKE_CAP = 1600
WINDOW_HOURS = 24
SEEN_TTL_DAYS = 30
PRICE_DROP_REPEAT = 0.95
MAX_DEALS = 60
MAX_ARTICLE_CHARS = 16000
MAX_PRICE_HISTORY_ENTRIES = 60
MAX_PRICE_HISTORY_KEYS = 400

CALENDAR_DAYS = 60
CALENDAR_NIGHTS = 7
CALENDAR_MAX_PRICE = 6000
CALENDAR_TIME_BUDGET = 900
MAX_CALENDARS = 8

MIN_HOTEL_DISCOUNT_PCT = 20
MAX_HOTEL_DEALS = 40
MAX_REPORT_HOTELS = 10
HOTEL_WINDOW_NIGHTS = 7
HOTEL_GUESTS = 2
HOTEL_TIME_BUDGET = 480
MAX_HOTEL_DETAILS_PER_CITY = 4

CHASE_PORTAL_CPP = 1.25
MAX_AWARD_OPTIONS = 60
AWARD_CASH_BUDGET = 180

HOTEL_SOURCE_NAMES = ["Google Hotels", "Booking.com", "Expedia", "Hotels.com"]

HOTEL_REGION_LABELS = {
    "caribbean": "Карибы",
    "mexico": "Мексика",
    "europe": "Европа",
    "us": "США",
}

HOTEL_DESTINATIONS = [
    {"city": "New York", "country": "USA", "region": "us", "search": "New York"},
    {"city": "Miami", "country": "USA", "region": "us", "search": "Miami"},
    {"city": "Las Vegas", "country": "USA", "region": "us", "search": "Las Vegas"},
    {"city": "Cancún", "country": "Mexico", "region": "mexico", "search": "Cancun"},
    {"city": "Riviera Maya", "country": "Mexico", "region": "mexico", "search": "Playa del Carmen"},
    {"city": "Los Cabos", "country": "Mexico", "region": "mexico", "search": "Los Cabos"},
    {"city": "Mexico City", "country": "Mexico", "region": "mexico", "search": "Mexico City"},
    {"city": "Punta Cana", "country": "Dominican Republic", "region": "caribbean", "search": "Punta Cana"},
    {"city": "Montego Bay", "country": "Jamaica", "region": "caribbean", "search": "Montego Bay"},
    {"city": "San Juan", "country": "Puerto Rico", "region": "caribbean", "search": "San Juan"},
    {"city": "London", "country": "United Kingdom", "region": "europe", "search": "London"},
    {"city": "Paris", "country": "France", "region": "europe", "search": "Paris"},
    {"city": "Barcelona", "country": "Spain", "region": "europe", "search": "Barcelona"},
    {"city": "Rome", "country": "Italy", "region": "europe", "search": "Rome"},
    {"city": "Lisbon", "country": "Portugal", "region": "europe", "search": "Lisbon"},
    {"city": "Amsterdam", "country": "Netherlands", "region": "europe", "search": "Amsterdam"},
]

REGION_LABELS = {
    "us": "США",
    "caribbean_latam": "Карибы / Латинская Америка",
    "europe": "Европа",
}

ORIGIN_CITIES = {"MCO": "Orlando", "MIA": "Miami"}
ALLOWED_REGIONS = {"us", "caribbean_latam", "europe"}

SOURCE_NAMES = [
    "Google Flights Explore",
    "Skyscanner",
    "Secret Flying",
    "The Flight Deal",
    "FareDealAlert",
    "Thrifty Traveler",
    "Going",
    "Jack's Flight Club",
    "Travelzoo",
    "X (Twitter)",
    "Facebook-группы",
]

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
STATE_PATH = os.path.join(BASE_DIR, "state", "travel.json")
REPORT_DIR = os.path.join(BASE_DIR, "reports")
REPORT_PATH = os.path.join(REPORT_DIR, "travel_latest.md")

# --------------------------------------------------------------------------
# HTTP
# --------------------------------------------------------------------------

UA = (
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/145.0.0.0 Safari/537.36"
)


def http_get(url, timeout=25, retries=0, headers=None):
    last = None
    for attempt in range(retries + 1):
        try:
            hdrs = {
                "User-Agent": UA,
                "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                "Accept-Language": "en-US,en;q=0.9",
                "Accept-Encoding": "identity",
                "Connection": "close",
            }
            if headers:
                hdrs.update(headers)
            req = urllib.request.Request(url, headers=hdrs)
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return resp.read().decode("utf-8", "replace")
        except Exception as exc:
            last = exc
            if attempt < retries:
                time.sleep(2 + attempt * 2)
    print(f"[warn] не удалось получить {url}: {last}", flush=True)
    return None


def http_post_json(url, payload, timeout=60, retries=0):
    body = json.dumps(payload).encode("utf-8")
    last = None
    for attempt in range(retries + 1):
        try:
            req = urllib.request.Request(
                url,
                data=body,
                headers={
                    "User-Agent": UA,
                    "Content-Type": "application/json",
                    "Accept": "application/json",
                },
            )
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return resp.read().decode("utf-8", "replace")
        except Exception as exc:
            last = exc
            if attempt < retries:
                time.sleep(2 + attempt * 2)
    print(f"[warn] не удалось отправить {url.split('?')[0]}: {last}", flush=True)
    return None


def write_summary(text):
    path = os.environ.get("GITHUB_STEP_SUMMARY")
    if not path:
        return
    try:
        with open(path, "a", encoding="utf-8") as fh:
            fh.write(text.rstrip() + "\n")
    except Exception:
        pass


# --------------------------------------------------------------------------
# Текст, даты, цены
# --------------------------------------------------------------------------


def strip_html(text):
    text = re.sub(r"<script.*?</script>|<style.*?</style>", " ", text or "", flags=re.S | re.I)
    text = re.sub(r"<[^>]+>", " ", text)
    text = html.unescape(text)
    return re.sub(r"\s+", " ", text).strip()


def parse_dt(value):
    value = (value or "").strip()
    if not value:
        return None
    try:
        dt = parsedate_to_datetime(value)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.astimezone(timezone.utc)
    except Exception:
        pass
    try:
        dt = datetime.fromisoformat(value.replace("Z", "+00:00"))
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.astimezone(timezone.utc)
    except Exception:
        return None


def to_num(value):
    try:
        return float(str(value).replace(",", "").replace("$", "").strip())
    except Exception:
        return None


def extract_price_usd(text):
    """Достаёт цену и переводит распространённые валюты в USD для первичного фильтра."""
    text = text or ""
    # Сначала валюты с явным кодом, чтобы «$178 CAD» не превратилось в $178 USD.
    patterns = [
        (r"(?:CA\$|CAD\s*\$?|\$)\s*([\d,]+(?:\.\d+)?)\s*CAD\b", 0.73),
        (r"(?:€|EUR)\s*([\d.,]+)", 1.08),
        (r"([\d.,]+)\s*EUR\b", 1.08),
        (r"(?:£|GBP)\s*([\d.,]+)", 1.27),
        (r"([\d.,]+)\s*GBP\b", 1.27),
        (r"\bUSD\s*\$?\s*([\d,]+(?:\.\d+)?)", 1.0),
        (r"(?:US\$|\$)\s*([\d,]+(?:\.\d+)?)", 1.0),
        (r"([\d,]+(?:\.\d+)?)\s*USD\b", 1.0),
    ]
    for pattern, rate in patterns:
        match = re.search(pattern, text, re.I)
        if not match:
            continue
        value = to_num(match.group(1))
        if value and value > 10:
            return value * rate
    return None


MONTHS = {
    "january": 1, "jan": 1,
    "february": 2, "feb": 2,
    "march": 3, "mar": 3,
    "april": 4, "apr": 4,
    "may": 5,
    "june": 6, "jun": 6,
    "july": 7, "jul": 7,
    "august": 8, "aug": 8,
    "september": 9, "sep": 9, "sept": 9,
    "october": 10, "oct": 10,
    "november": 11, "nov": 11,
    "december": 12, "dec": 12,
}

MONTH_NAMES = "|".join(sorted(MONTHS.keys(), key=len, reverse=True))


def _safe_date(year, month, day):
    try:
        return date(int(year), int(month), int(day))
    except Exception:
        return None


def _infer_year(month, day, now_date, published=None):
    base = published.year if published else now_date.year
    candidate = _safe_date(base, month, day)
    if candidate and candidate < now_date:
        candidate = _safe_date(base + 1, month, day)
    return candidate


def parse_date_range(snippet, now_date, published=None):
    """Ищет конкретный диапазон дат в коротком фрагменте."""
    text = (snippet or "").replace("\u00a0", " ")
    text = re.sub(r"(\d)(st|nd|rd|th)\b", r"\1", text, flags=re.I)

    # ISO-даты (например, параметры Skyscanner)
    iso = re.findall(r"\b(20\d{2})-(\d{2})-(\d{2})\b", text)
    if len(iso) >= 2:
        d1 = _safe_date(*iso[0])
        d2 = _safe_date(*iso[1])
        if d1 and d2 and d2 > d1:
            return d1, d2

    # April 21 - 28, 2027
    m = re.search(
        rf"\b({MONTH_NAMES})\s+(\d{{1,2}})\s*(?:-|–|—|to|and)\s*(\d{{1,2}})(?:,)?\s*(20\d{{2}})\b",
        text,
        re.I,
    )
    if m:
        month = MONTHS[m.group(1).lower()]
        year = int(m.group(4))
        d1 = _safe_date(year, month, m.group(2))
        d2 = _safe_date(year, month, m.group(3))
        if d1 and d2 and d2 > d1:
            return d1, d2

    # April 21, 2027 - April 28, 2027
    m = re.search(
        rf"\b({MONTH_NAMES})\s+(\d{{1,2}})(?:,)?\s*(20\d{{2}})\s*(?:-|–|—|to)\s*"
        rf"({MONTH_NAMES})\s+(\d{{1,2}})(?:,)?\s*(20\d{{2}})\b",
        text,
        re.I,
    )
    if m:
        d1 = _safe_date(m.group(3), MONTHS[m.group(1).lower()], m.group(2))
        d2 = _safe_date(m.group(6), MONTHS[m.group(4).lower()], m.group(5))
        if d1 and d2 and d2 > d1:
            return d1, d2

    # 21 - 28 April 2027
    m = re.search(
        rf"\b(\d{{1,2}})\s*(?:-|–|—|to)\s*(\d{{1,2}})\s+({MONTH_NAMES})(?:,)?\s*(20\d{{2}})?\b",
        text,
        re.I,
    )
    if m:
        month = MONTHS[m.group(3).lower()]
        year = int(m.group(4)) if m.group(4) else (published.year if published else now_date.year)
        d1 = _safe_date(year, month, m.group(1))
        d2 = _safe_date(year, month, m.group(2))
        if d1 and d2 and d2 > d1:
            if not m.group(4) and d1 < now_date:
                d1 = _safe_date(year + 1, month, m.group(1))
                d2 = _safe_date(year + 1, month, m.group(2))
            if d1 and d2 and d2 > d1:
                return d1, d2

    # 21 April - 28 April 2027
    m = re.search(
        rf"\b(\d{{1,2}})\s+({MONTH_NAMES})(?:,)?\s*(20\d{{2}})?\s*(?:-|–|—|to)\s*"
        rf"(\d{{1,2}})\s+({MONTH_NAMES})(?:,)?\s*(20\d{{2}})?\b",
        text,
        re.I,
    )
    if m:
        year = int(m.group(6) or m.group(3) or (published.year if published else now_date.year))
        d1 = _safe_date(year, MONTHS[m.group(2).lower()], m.group(1))
        d2 = _safe_date(year, MONTHS[m.group(5).lower()], m.group(4))
        if d1 and d2 and d2 > d1:
            if not (m.group(6) or m.group(3)) and d1 < now_date:
                d1 = _safe_date(year + 1, MONTHS[m.group(2).lower()], m.group(1))
                d2 = _safe_date(year + 1, MONTHS[m.group(5).lower()], m.group(4))
            if d1 and d2 and d2 > d1:
                return d1, d2

    return None, None


def parse_dates_from_text(text, now_date, published=None):
    if not text:
        return None, None
    # Сначала ищем блок Sample Travel Date — он есть у The Flight Deal / FareDealAlert.
    m = re.search(r"Sample\s+Travel\s+Date:?\s*(.{0,320})", text, re.I | re.S)
    if m:
        d1, d2 = parse_date_range(m.group(1), now_date, published)
        if d1 and d2:
            return d1, d2
    # Затем — первый конкретный диапазон в тексте.
    d1, d2 = parse_date_range(text, now_date, published)
    return d1, d2


def parse_published_from_html(raw_html, article_text, url=""):
    if raw_html:
        m = re.search(
            r'<meta[^>]+(?:property|name)=["\'](?:article:published_time|pubdate|datePublished)["\'][^>]+content=["\']([^"\']+)',
            raw_html,
            re.I,
        )
        if m:
            dt = parse_dt(m.group(1))
            if dt:
                return dt
        m = re.search(r'<time[^>]+datetime=["\']([^"\']+)', raw_html, re.I)
        if m:
            dt = parse_dt(m.group(1))
            if dt:
                return dt
    if article_text:
        m = re.search(rf"\b({MONTH_NAMES})\s+(\d{{1,2}}),?\s+(20\d{{2}})\b", article_text, re.I)
        if m:
            try:
                d = date(int(m.group(3)), MONTHS[m.group(1).lower()], int(m.group(2)))
                return datetime(d.year, d.month, d.day, 12, 0, tzinfo=timezone.utc)
            except Exception:
                pass
    # /2026/12/28/ в URL
    m = re.search(r"/(20\d{2})/(\d{1,2})/(\d{1,2})/", url or "")
    if m:
        d = _safe_date(m.group(1), m.group(2), m.group(3))
        if d:
            return datetime(d.year, d.month, d.day, 12, 0, tzinfo=timezone.utc)
    return None


# --------------------------------------------------------------------------
# Аэропорты и регионы
# --------------------------------------------------------------------------

AIRPORT_META = {}


def _add(code, city, country, region):
    AIRPORT_META[code] = {"city": city, "country": country, "region": region}


# США
for _code, _city in [
    ("MCO", "Orlando"), ("MIA", "Miami"), ("FLL", "Fort Lauderdale"), ("PBI", "West Palm Beach"),
    ("TPA", "Tampa"), ("JAX", "Jacksonville"), ("RSW", "Fort Myers"), ("JFK", "New York"),
    ("LGA", "New York"), ("EWR", "Newark"), ("BOS", "Boston"), ("PHL", "Philadelphia"),
    ("DCA", "Washington"), ("IAD", "Washington"), ("BWI", "Baltimore"), ("ATL", "Atlanta"),
    ("ORD", "Chicago"), ("MDW", "Chicago"), ("DFW", "Dallas"), ("DAL", "Dallas"),
    ("IAH", "Houston"), ("HOU", "Houston"), ("DEN", "Denver"), ("LAX", "Los Angeles"),
    ("SNA", "Santa Ana"), ("SAN", "San Diego"), ("SFO", "San Francisco"), ("OAK", "Oakland"),
    ("SJC", "San Jose"), ("SEA", "Seattle"), ("PDX", "Portland"), ("LAS", "Las Vegas"),
    ("PHX", "Phoenix"), ("SLC", "Salt Lake City"), ("MSP", "Minneapolis"), ("DTW", "Detroit"),
    ("CLT", "Charlotte"), ("RDU", "Raleigh"), ("BNA", "Nashville"), ("MSY", "New Orleans"),
    ("AUS", "Austin"), ("SAT", "San Antonio"), ("MCI", "Kansas City"), ("STL", "St. Louis"),
    ("IND", "Indianapolis"), ("CMH", "Columbus"), ("PIT", "Pittsburgh"), ("BUF", "Buffalo"),
    ("ROC", "Rochester"), ("SYR", "Syracuse"), ("ALB", "Albany"), ("BDL", "Hartford"),
    ("PVD", "Providence"), ("RIC", "Richmond"), ("ORF", "Norfolk"), ("CHS", "Charleston"),
    ("SAV", "Savannah"), ("HNL", "Honolulu"), ("OGG", "Kahului"), ("KOA", "Kona"),
    ("LIH", "Lihue"), ("ANC", "Anchorage"), ("ABQ", "Albuquerque"), ("BOI", "Boise"),
    ("OKC", "Oklahoma City"), ("TUL", "Tulsa"), ("OMA", "Omaha"), ("DSM", "Des Moines"),
    ("MKE", "Milwaukee"), ("CLE", "Cleveland"), ("CVG", "Cincinnati"), ("LOU", "Louisville"),
    ("MEM", "Memphis"), ("BHM", "Birmingham"), ("JAN", "Jackson"), ("LIT", "Little Rock"),
    ("ELP", "El Paso"), ("TUS", "Tucson"), ("RNO", "Reno"), ("SMF", "Sacramento"),
    ("SJU", "San Juan"), ("STT", "St. Thomas"), ("STX", "St. Croix"),
]:
    _add(_code, _city, "USA", "us")

# Пуэрто-Рико и Виргинские острова — Карибы по смыслу порога, хотя это США.
_add("SJU", "San Juan", "Puerto Rico", "caribbean_latam")
_add("STT", "St. Thomas", "US Virgin Islands", "caribbean_latam")
_add("STX", "St. Croix", "US Virgin Islands", "caribbean_latam")

# Карибы и Латинская Америка
for _code, _city, _country in [
    ("CUN", "Cancún", "Mexico"), ("MEX", "Mexico City", "Mexico"), ("GDL", "Guadalajara", "Mexico"),
    ("PVR", "Puerto Vallarta", "Mexico"), ("SJD", "Los Cabos", "Mexico"), ("MTY", "Monterrey", "Mexico"),
    ("TIJ", "Tijuana", "Mexico"), ("MID", "Mérida", "Mexico"), ("OAX", "Oaxaca", "Mexico"),
    ("HAV", "Havana", "Cuba"), ("VRA", "Varadero", "Cuba"), ("MBJ", "Montego Bay", "Jamaica"),
    ("KIN", "Kingston", "Jamaica"), ("PUJ", "Punta Cana", "Dominican Republic"),
    ("SDQ", "Santo Domingo", "Dominican Republic"), ("STI", "Santiago", "Dominican Republic"),
    ("POP", "Puerto Plata", "Dominican Republic"), ("NAS", "Nassau", "Bahamas"),
    ("AUA", "Aruba", "Aruba"), ("CUR", "Curaçao", "Curaçao"), ("BON", "Bonaire", "Bonaire"),
    ("SXM", "St. Maarten", "St. Maarten"), ("ANU", "Antigua", "Antigua and Barbuda"),
    ("BGI", "Barbados", "Barbados"), ("POS", "Port of Spain", "Trinidad and Tobago"),
    ("GND", "Grenada", "Grenada"), ("SVD", "St. Vincent", "St. Vincent"),
    ("UVF", "St. Lucia", "St. Lucia"), ("DOM", "Dominica", "Dominica"),
    ("SKB", "St. Kitts", "St. Kitts"), ("BZE", "Belize City", "Belize"),
    ("RTB", "Roatán", "Honduras"), ("SJO", "San José", "Costa Rica"), ("LIR", "Liberia", "Costa Rica"),
    ("PTY", "Panama City", "Panama"), ("GUA", "Guatemala City", "Guatemala"),
    ("SAL", "San Salvador", "El Salvador"), ("TGU", "Tegucigalpa", "Honduras"),
    ("MGA", "Managua", "Nicaragua"), ("BOG", "Bogotá", "Colombia"), ("MDE", "Medellín", "Colombia"),
    ("CTG", "Cartagena", "Colombia"), ("CLO", "Cali", "Colombia"), ("LIM", "Lima", "Peru"),
    ("CUZ", "Cusco", "Peru"), ("UIO", "Quito", "Ecuador"), ("GYE", "Guayaquil", "Ecuador"),
    ("CCS", "Caracas", "Venezuela"), ("MVD", "Montevideo", "Uruguay"), ("EZE", "Buenos Aires", "Argentina"),
    ("AEP", "Buenos Aires", "Argentina"), ("SCL", "Santiago", "Chile"), ("GRU", "São Paulo", "Brazil"),
    ("GIG", "Rio de Janeiro", "Brazil"), ("BSB", "Brasília", "Brazil"), ("SSA", "Salvador", "Brazil"),
    ("REC", "Recife", "Brazil"), ("FOR", "Fortaleza", "Brazil"), ("MAO", "Manaus", "Brazil"),
    ("CNF", "Belo Horizonte", "Brazil"), ("POA", "Porto Alegre", "Brazil"), ("CWB", "Curitiba", "Brazil"),
    ("FLN", "Florianópolis", "Brazil"), ("GYN", "Goiânia", "Brazil"), ("VVI", "Santa Cruz", "Bolivia"),
    ("LPB", "La Paz", "Bolivia"), ("ASU", "Asunción", "Paraguay"),
]:
    _add(_code, _city, _country, "caribbean_latam")

# Европа
for _code, _city, _country in [
    ("LHR", "London", "United Kingdom"), ("LGW", "London", "United Kingdom"),
    ("STN", "London", "United Kingdom"), ("LTN", "London", "United Kingdom"),
    ("LCY", "London", "United Kingdom"), ("MAN", "Manchester", "United Kingdom"),
    ("EDI", "Edinburgh", "United Kingdom"), ("GLA", "Glasgow", "United Kingdom"),
    ("BHX", "Birmingham", "United Kingdom"), ("DUB", "Dublin", "Ireland"),
    ("SNN", "Shannon", "Ireland"), ("ORK", "Cork", "Ireland"),
    ("CDG", "Paris", "France"), ("ORY", "Paris", "France"), ("NCE", "Nice", "France"),
    ("LYS", "Lyon", "France"), ("MRS", "Marseille", "France"), ("TLS", "Toulouse", "France"),
    ("BOD", "Bordeaux", "France"), ("NTE", "Nantes", "France"),
    ("AMS", "Amsterdam", "Netherlands"), ("BRU", "Brussels", "Belgium"), ("LUX", "Luxembourg", "Luxembourg"),
    ("FRA", "Frankfurt", "Germany"), ("MUC", "Munich", "Germany"), ("BER", "Berlin", "Germany"),
    ("DUS", "Düsseldorf", "Germany"), ("HAM", "Hamburg", "Germany"), ("CGN", "Cologne", "Germany"),
    ("STR", "Stuttgart", "Germany"), ("ZRH", "Zurich", "Switzerland"), ("GVA", "Geneva", "Switzerland"),
    ("VIE", "Vienna", "Austria"), ("PRG", "Prague", "Czechia"), ("BUD", "Budapest", "Hungary"),
    ("WAW", "Warsaw", "Poland"), ("KRK", "Krakow", "Poland"), ("GDN", "Gdansk", "Poland"),
    ("CPH", "Copenhagen", "Denmark"), ("ARN", "Stockholm", "Sweden"), ("OSL", "Oslo", "Norway"),
    ("HEL", "Helsinki", "Finland"), ("KEF", "Reykjavik", "Iceland"),
    ("MAD", "Madrid", "Spain"), ("BCN", "Barcelona", "Spain"), ("AGP", "Malaga", "Spain"),
    ("PMI", "Palma de Mallorca", "Spain"), ("VLC", "Valencia", "Spain"), ("SVQ", "Seville", "Spain"),
    ("BIO", "Bilbao", "Spain"), ("LIS", "Lisbon", "Portugal"), ("OPO", "Porto", "Portugal"),
    ("FAO", "Faro", "Portugal"), ("FCO", "Rome", "Italy"), ("MXP", "Milan", "Italy"),
    ("LIN", "Milan", "Italy"), ("BGY", "Milan", "Italy"), ("VCE", "Venice", "Italy"),
    ("NAP", "Naples", "Italy"), ("BLQ", "Bologna", "Italy"), ("FLR", "Florence", "Italy"),
    ("PSA", "Pisa", "Italy"), ("CTA", "Catania", "Italy"), ("PMO", "Palermo", "Italy"),
    ("ATH", "Athens", "Greece"), ("SKG", "Thessaloniki", "Greece"), ("HER", "Crete", "Greece"),
    ("CHQ", "Chania", "Greece"), ("RHO", "Rhodes", "Greece"), ("CFU", "Corfu", "Greece"),
    ("JTR", "Santorini", "Greece"), ("JMK", "Mykonos", "Greece"),
    ("IST", "Istanbul", "Turkey"), ("SAW", "Istanbul", "Turkey"), ("AYT", "Antalya", "Turkey"),
    ("SPU", "Split", "Croatia"), ("DBV", "Dubrovnik", "Croatia"), ("ZAG", "Zagreb", "Croatia"),
    ("LJU", "Ljubljana", "Slovenia"), ("BTS", "Bratislava", "Slovakia"), ("OTP", "Bucharest", "Romania"),
    ("SOF", "Sofia", "Bulgaria"), ("BEG", "Belgrade", "Serbia"), ("TGD", "Podgorica", "Montenegro"),
    ("SJJ", "Sarajevo", "Bosnia"), ("TIA", "Tirana", "Albania"), ("SKP", "Skopje", "North Macedonia"),
    ("MLA", "Malta", "Malta"), ("LCA", "Larnaca", "Cyprus"), ("TLL", "Tallinn", "Estonia"),
    ("RIX", "Riga", "Latvia"), ("VNO", "Vilnius", "Lithuania"), ("KBP", "Kyiv", "Ukraine"),
]:
    _add(_code, _city, _country, "europe")

AIRPORT_ALIASES = {
    "new york": "JFK", "nyc": "JFK", "washington": "DCA", "washington dc": "DCA",
    "orlando": "MCO", "miami": "MIA", "fort lauderdale": "FLL", "west palm beach": "PBI",
    "tampa": "TPA", "jacksonville": "JAX", "los angeles": "LAX", "san francisco": "SFO",
    "las vegas": "LAS", "chicago": "ORD", "dallas": "DFW", "houston": "IAH", "denver": "DEN",
    "seattle": "SEA", "boston": "BOS", "philadelphia": "PHL", "atlanta": "ATL", "phoenix": "PHX",
    "salt lake city": "SLC", "minneapolis": "MSP", "detroit": "DTW", "charlotte": "CLT",
    "raleigh": "RDU", "nashville": "BNA", "new orleans": "MSY", "austin": "AUS",
    "san antonio": "SAT", "san diego": "SAN", "portland": "PDX", "honolulu": "HNL",
    "maui": "OGG", "kona": "KOA", "kauai": "LIH", "anchorage": "ANC",
    "cancun": "CUN", "mexico city": "MEX", "puerto vallarta": "PVR", "los cabos": "SJD",
    "cabo": "SJD", "montego bay": "MBJ", "kingston": "KIN", "punta cana": "PUJ",
    "santo domingo": "SDQ", "san juan": "SJU", "nassau": "NAS", "aruba": "AUA",
    "curacao": "CUR", "san jose": "SJO", "liberia": "LIR", "panama city": "PTY",
    "bogota": "BOG", "medellin": "MDE", "cartagena": "CTG", "lima": "LIM", "quito": "UIO",
    "guayaquil": "GYE", "buenos aires": "EZE", "santiago": "SCL", "montevideo": "MVD",
    "rio de janeiro": "GIG", "sao paulo": "GRU", "brasilia": "BSB", "salvador": "SSA",
    "recife": "REC", "fortaleza": "FOR", "belo horizonte": "CNF", "porto alegre": "POA",
    "curitiba": "CWB", "florianopolis": "FLN", "havana": "HAV", "varadero": "VRA",
    "london": "LHR", "paris": "CDG", "madrid": "MAD", "barcelona": "BCN", "rome": "FCO",
    "milan": "MXP", "venice": "VCE", "naples": "NAP", "florence": "FLR", "lisbon": "LIS",
    "porto": "OPO", "amsterdam": "AMS", "brussels": "BRU", "frankfurt": "FRA", "munich": "MUC",
    "berlin": "BER", "zurich": "ZRH", "geneva": "GVA", "vienna": "VIE", "prague": "PRG",
    "budapest": "BUD", "warsaw": "WAW", "krakow": "KRK", "copenhagen": "CPH", "stockholm": "ARN",
    "oslo": "OSL", "helsinki": "HEL", "reykjavik": "KEF", "athens": "ATH", "istanbul": "IST",
    "dublin": "DUB", "shannon": "SNN", "edinburgh": "EDI", "manchester": "MAN", "glasgow": "GLA",
    "nice": "NCE", "marseille": "MRS", "lyon": "LYS", "toulouse": "TLS", "bordeaux": "BOD",
    "malaga": "AGP", "palma": "PMI", "valencia": "VLC", "seville": "SVQ", "bilbao": "BIO",
    "faro": "FAO", "split": "SPU", "dubrovnik": "DBV", "zagreb": "ZAG", "belgrade": "BEG",
    "bucharest": "OTP", "sofia": "SOF", "santorini": "JTR", "mykonos": "JMK", "crete": "HER",
    "rhodes": "RHO", "corfu": "CFU", "malta": "MLA", "larnaca": "LCA", "tallinn": "TLL",
    "riga": "RIX", "vilnius": "VNO",
}

CITY_TO_AIRPORT = dict(AIRPORT_ALIASES)
for _code, _info in AIRPORT_META.items():
    _city_key = (_info.get("city") or "").lower()
    if _city_key and _city_key not in CITY_TO_AIRPORT:
        CITY_TO_AIRPORT[_city_key] = _code


def resolve_origins(text, explicit=""):
    explicit = (explicit or "").upper()
    if explicit in ORIGIN_CITIES:
        return [explicit]
    found = []
    if re.search(r"\bMCO\b|\bOrlando\b", text or "", re.I):
        found.append("MCO")
    if re.search(r"\bMIA\b|\bMiami\b", text or "", re.I):
        found.append("MIA")
    return found


def resolve_destination(text, origins):
    text = text or ""
    # 1. Явный код после Destination:
    m = re.search(r"\bDestination:\s*([A-Z]{3})\b", text)
    if m and m.group(1) in AIRPORT_META:
        return m.group(1)

    # 2. Названия городов (сначала более длинные, чтобы «san francisco» не стал «san»).
    low = text.lower()
    for city, code in sorted(CITY_TO_AIRPORT.items(), key=lambda item: len(item[0]), reverse=True):
        if code in origins and code in ORIGIN_CITIES:
            continue
        if city in ("orlando", "miami") and code in origins:
            continue
        if re.search(r"\b" + re.escape(city) + r"\b", low) and code in AIRPORT_META:
            if code in origins:
                continue
            return code

    # 3. Трёхбуквенные коды в тексте.
    for code in re.findall(r"\b([A-Z]{3})\b", text):
        if code in origins:
            continue
        if code in AIRPORT_META:
            return code
    return ""


def airport_info(code):
    return AIRPORT_META.get((code or "").upper()) or {}


# --------------------------------------------------------------------------
# Источники
# --------------------------------------------------------------------------


class LinkExtractor(HTMLParser):
    def __init__(self):
        super().__init__()
        self.links = []
        self._href = None
        self._buf = []

    def handle_starttag(self, tag, attrs):
        if tag == "a":
            self._href = dict(attrs).get("href")
            self._buf = []

    def handle_data(self, data):
        if self._href:
            self._buf.append(data)

    def handle_endtag(self, tag):
        if tag == "a" and self._href:
            label = strip_html(" ".join(self._buf))
            if label:
                self.links.append((self._href, label))
            self._href = None
            self._buf = []


def extract_links(html_text, base_url):
    parser = LinkExtractor()
    try:
        parser.feed(html_text or "")
    except Exception:
        return []
    out = []
    for href, label in parser.links:
        if not href:
            continue
        href = urllib.parse.urljoin(base_url, html.unescape(href))
        out.append((href, label))
    return out


def parse_rss_items(xml_text):
    out = []
    if not xml_text:
        return out
    try:
        root = ET.fromstring(xml_text.encode("utf-8", "replace"))
    except Exception as exc:
        print(f"[warn] RSS не разобрался: {exc}", flush=True)
        return out
    for item in root.findall(".//item"):
        title = strip_html(item.findtext("title") or "")
        link = (item.findtext("link") or "").strip()
        desc = item.findtext("description") or ""
        content = item.findtext("{http://purl.org/rss/1.0/modules/content/}encoded") or ""
        pub = parse_dt(item.findtext("pubDate"))
        body = strip_html(desc + " " + content)[:MAX_ARTICLE_CHARS]
        if title and link:
            out.append({"title": title, "link": link, "text": body, "published": pub, "extra": {}})
    return out


def parse_atom_items(xml_text):
    out = []
    if not xml_text:
        return out
    try:
        root = ET.fromstring(xml_text.encode("utf-8", "replace"))
    except Exception:
        return out
    ns = "{http://www.w3.org/2005/Atom}"
    for entry in root.findall(f".//{ns}entry"):
        title = strip_html(entry.findtext(f"{ns}title") or "")
        content = entry.findtext(f"{ns}content") or entry.findtext(f"{ns}summary") or ""
        link = ""
        node = entry.find(f"{ns}link")
        if node is not None:
            link = node.get("href") or ""
        if not link:
            link = (entry.findtext(f"{ns}id") or "").strip()
        pub = parse_dt(entry.findtext(f"{ns}published") or entry.findtext(f"{ns}updated"))
        body = strip_html(content)[:MAX_ARTICLE_CHARS]
        if title and link:
            out.append({"title": title, "link": link, "text": body, "published": pub, "extra": {}})
    return out


def parse_feed(xml_text):
    low = (xml_text or "")[:2000].lower()
    if "<rss" in low or "<rdf:rdf" in low:
        return parse_rss_items(xml_text)
    if "<feed" in low:
        return parse_atom_items(xml_text)
    items = parse_rss_items(xml_text)
    return items if items else parse_atom_items(xml_text)


def fetch_feed(source, urls):
    for url in urls:
        text = http_get(url, timeout=30, retries=1)
        if not text:
            continue
        items = parse_feed(text)
        if items:
            return items
    return []


def fetch_secretflying():
    page = http_get("https://www.secretflying.com/", timeout=30, retries=1)
    if not page:
        return []
    out = []
    seen = set()
    for href, label in extract_links(page, "https://www.secretflying.com/"):
        if "/posts/" not in href or "/category/" in href:
            continue
        if href in seen:
            continue
        low = label.lower()
        if len(label) < 20:
            continue
        if not any(token in low for token in ("roundtrip", "error fare", "mistake", "$", "€", "£", "one-way")):
            continue
        seen.add(href)
        out.append({"title": label, "link": href, "text": label, "published": None, "extra": {}})
        if len(out) >= 30:
            break
    return out


def fetch_going():
    # Публичной RSS-ленты у Going нет; пробуем известные адреса, затем главную.
    items = fetch_feed("Going", ["https://www.going.com/feed/", "https://www.going.com/feed", "https://www.going.com/rss"])
    if items:
        return items
    page = http_get("https://www.going.com/", timeout=25, retries=0)
    if not page:
        return []
    out = []
    seen = set()
    for href, label in extract_links(page, "https://www.going.com/"):
        if href in seen or "/deals/" not in href:
            continue
        if not re.search(r"\$\s?\d", label):
            continue
        seen.add(href)
        out.append({"title": label, "link": href, "text": label, "published": None, "extra": {}})
    return out


def fetch_jacksflightclub():
    page = http_get("https://members.jacksflightclub.com/articles", timeout=25, retries=0)
    if not page:
        return []
    out = []
    seen = set()
    for href, label in extract_links(page, "https://members.jacksflightclub.com/"):
        if "/articles/" not in href or href in seen:
            continue
        if not re.search(r"\$\s?\d", label):
            continue
        seen.add(href)
        out.append({"title": label, "link": href, "text": label, "published": None, "extra": {}})
    return out


def fetch_skyscanner():
    """Публичная страница Skyscanner часто закрыта антибот-проверкой; при удаче разбираем цены."""
    today = datetime.now(timezone.utc).date()
    dep = today + timedelta(days=45)
    ret = dep + timedelta(days=7)
    out = []
    for origin, dest in (("mco", "cun"), ("mia", "cun"), ("mco", "lhr")):
        url = f"https://www.skyscanner.com/transport/flights/{origin}/{dest}/{dep:%y%m%d}/{ret:%y%m%d}/"
        page = http_get(url, timeout=20, retries=0)
        if not page:
            continue
        low = page.lower()
        if "captcha" in low or "are you a person" in low or "px-captcha" in low:
            continue
        prices = [float(x) for x in re.findall(r'"price"\s*:\s*"?([0-9]+(?:\.[0-9]+)?)', page)]
        prices = [p for p in prices if 20 <= p <= 5000]
        if not prices:
            continue
        origin_code = origin.upper()
        dest_code = dest.upper()
        out.append(
            {
                "title": f"Skyscanner: {origin_code} - {dest_code} roundtrip from ${min(prices):.0f}",
                "link": url,
                "text": f"Skyscanner roundtrip {origin_code} {dest_code} {dep.isoformat()} {ret.isoformat()}",
                "published": None,
                "extra": {
                    "prebuilt": True,
                    "origin": origin_code,
                    "destination": dest_code,
                    "dep": dep.isoformat(),
                    "ret": ret.isoformat(),
                    "price": min(prices),
                },
            }
        )
    return out


FEEDS = [
    ("The Flight Deal", ["https://www.theflightdeal.com/feed/"]),
    ("FareDealAlert", ["https://faredealalert.com/feed/"]),
    ("Thrifty Traveler", ["https://thriftytraveler.com/feed/"]),
    ("Travelzoo", ["https://www.travelzoo.com/feed/"]),
]

X_ACCOUNTS = [
    "SecretFlying",
    "TheFlightDeal",
    "FareDealAlert",
    "thriftytraveler",
    "Travelzoo",
    "travelhacked",
]

FACEBOOK_GROUPS = [
    (
        "Flight Deals - Cheap airline tickets!",
        "https://www.facebook.com/groups/flight.deals.cheap.tickets/",
    ),
    (
        "Travel Deals! Flight Deals, Hotel Deals, Cruise Deals",
        "https://www.facebook.com/groups/travel.deals.flight.deals.hotel.deals/",
    ),
    (
        "Секреты Экономии в США",
        "https://www.facebook.com/groups/tips.to.save.money/",
    ),
]

SOCIAL_URL_RE = re.compile(r"https?://[^\s<>\"']+")
SOCIAL_SOURCES = {"X (Twitter)", "Facebook-группы"}
SOCIAL_HOSTS = (
    "x.com/",
    "twitter.com/",
    "facebook.com/",
    "fb.com/",
    "fb.watch/",
    "instagram.com/",
)


def parse_social_dt(value):
    dt = parse_dt(value)
    if dt:
        return dt
    text = str(value or "").strip()
    if not text:
        return None
    for fmt in ("%a %b %d %H:%M:%S %z %Y", "%a %b %d %H:%M:%S %Y"):
        try:
            parsed = datetime.strptime(text, fmt)
            if parsed.tzinfo is None:
                parsed = parsed.replace(tzinfo=timezone.utc)
            return parsed.astimezone(timezone.utc)
        except Exception:
            continue
    return None


def apify_token():
    return (os.environ.get("APIFY_TOKEN") or "").strip()


def apify_dataset_items(actor, payload, timeout=240):
    token = apify_token()
    if not token:
        return []
    url = (
        f"https://api.apify.com/v2/acts/{actor}/run-sync-get-dataset-items"
        f"?token={urllib.parse.quote(token, safe='')}"
    )
    try:
        text = http_post_json(url, payload, timeout=timeout)
    except Exception as exc:
        print(f"[warn] Apify {actor}: {exc}", flush=True)
        return []
    if not text:
        return []
    try:
        data = json.loads(text)
    except Exception as exc:
        print(f"[warn] Apify {actor}: json {exc}", flush=True)
        return []
    if isinstance(data, dict):
        error = data.get("error")
        if error:
            print(f"[warn] Apify {actor}: {str(error)[:180]}", flush=True)
        return []
    return data if isinstance(data, list) else []


def social_external_link(text, fallback=""):
    for match in SOCIAL_URL_RE.findall(text or ""):
        url = match.rstrip(".,);!?")
        low = url.lower()
        if any(
            host in low
            for host in (
                "x.com/",
                "twitter.com/",
                "t.co/",
                "facebook.com/",
                "fb.com/",
                "fb.watch/",
                "instagram.com/",
            )
        ):
            continue
        return url
    return fallback or ""


def fetch_x():
    """X (Twitter) через Apify: нужен секрет APIFY_TOKEN, без него источник молча пропускается."""
    if not apify_token():
        return []
    payload = {"twitterHandles": X_ACCOUNTS, "maxItems": 30, "sort": "Latest"}
    data = apify_dataset_items("apidojo~tweet-scraper", payload, timeout=240)
    out = []
    seen = set()
    for tweet in data or []:
        if not isinstance(tweet, dict):
            continue
        body = strip_html(tweet.get("text") or tweet.get("fullText") or "")
        card = tweet.get("card") or {}
        if isinstance(card, dict):
            extra = " ".join(
                str(card.get(key) or "") for key in ("title", "description")
            ).strip()
            if extra:
                body = f"{body} {extra}".strip()
        post_url = tweet.get("url") or tweet.get("twitterUrl") or ""
        published = parse_social_dt(tweet.get("createdAt") or tweet.get("created_at"))
        if not body or not post_url or published is None:
            continue
        link = social_external_link(body, post_url)
        key = post_url or link
        if key in seen:
            continue
        seen.add(key)
        out.append(
            {
                "title": body[:140],
                "link": link,
                "text": body,
                "published": published,
                "extra": {},
            }
        )
    return out


def fetch_facebook_groups():
    """Публичные Facebook-группы через Apify; без APIFY_TOKEN источник пропускается."""
    if not apify_token():
        return []
    payload = {
        "startUrls": [{"url": url} for _, url in FACEBOOK_GROUPS],
        "resultsLimit": 10,
        "viewOption": "CHRONOLOGICAL",
        "onlyPostsNewerThan": "1 day",
    }
    data = apify_dataset_items("apify~facebook-groups-scraper", payload, timeout=240)
    out = []
    seen = set()
    for post in data or []:
        if not isinstance(post, dict):
            continue
        text = strip_html(post.get("text") or "")
        preview = " ".join(
            part
            for part in (
                str(post.get("previewTitle") or "").strip(),
                str(post.get("previewDescription") or "").strip(),
            )
            if part
        )
        post_title = strip_html(post.get("title") or "")
        body = " ".join(part for part in (post_title, text, preview) if part).strip()
        post_url = post.get("url") or ""
        published = parse_social_dt(post.get("time"))
        if not body or not post_url or published is None:
            continue
        external = ""
        raw_link = post.get("link")
        if isinstance(raw_link, str) and raw_link.startswith("http"):
            external = raw_link
        if not external:
            action = post.get("actionLink")
            if isinstance(action, dict):
                candidate = action.get("url") or ""
                if isinstance(candidate, str) and candidate.startswith("http"):
                    external = candidate
        if not external:
            external = social_external_link(body, post_url)
        if "facebook.com" in external.lower():
            external = post_url
        key = post_url or external
        if key in seen:
            continue
        seen.add(key)
        out.append(
            {
                "title": (text or post_title or preview)[:140],
                "link": external or post_url,
                "text": body,
                "published": published,
                "extra": {},
            }
        )
    return out


def init_source_status():
    return {
        name: {"name": name, "status": "not_run", "found": 0, "note": ""}
        for name in SOURCE_NAMES
    }


def collect_raw(now, source_status):
    raw = []
    source_fetchers = [
        ("Secret Flying", fetch_secretflying),
        ("The Flight Deal", lambda: fetch_feed("The Flight Deal", FEEDS[0][1])),
        ("FareDealAlert", lambda: fetch_feed("FareDealAlert", FEEDS[1][1])),
        ("Thrifty Traveler", lambda: fetch_feed("Thrifty Traveler", FEEDS[2][1])),
        ("Travelzoo", lambda: fetch_feed("Travelzoo", FEEDS[3][1])),
        ("Going", fetch_going),
        ("Jack's Flight Club", fetch_jacksflightclub),
        ("Skyscanner", fetch_skyscanner),
        ("X (Twitter)", fetch_x),
        ("Facebook-группы", fetch_facebook_groups),
    ]
    for name, fetcher in source_fetchers:
        if name in ("X (Twitter)", "Facebook-группы") and not apify_token():
            source_status[name] = {
                "name": name,
                "status": "not_run",
                "found": 0,
                "note": "нет APIFY_TOKEN — пропущено",
            }
            print(f"[info] {name}: пропущено (нет APIFY_TOKEN)", flush=True)
            write_summary(f"- {name}: пропущено (нет APIFY_TOKEN)")
            continue
        try:
            got = fetcher() or []
        except Exception as exc:
            print(f"[warn] источник {name} упал: {exc}", flush=True)
            got = []
            source_status[name] = {"name": name, "status": "error", "found": 0, "note": str(exc)[:120]}
        if name not in source_status or source_status[name]["status"] not in ("error",):
            if got:
                note = f"{len(got)} постов"
                if name == "X (Twitter)":
                    note = f"{len(got)} постов · {len(X_ACCOUNTS)} аккаунтов"
                elif name == "Facebook-группы":
                    note = f"{len(got)} постов · {len(FACEBOOK_GROUPS)} групп"
                source_status[name] = {"name": name, "status": "ok", "found": len(got), "note": note}
            else:
                note = "нет свежих постов"
                if name in ("Going", "Jack's Flight Club"):
                    note = "публичная лента без предложений"
                elif name == "Skyscanner":
                    note = "антибот-проверка или нет данных"
                elif name in ("X (Twitter)", "Facebook-группы"):
                    note = "нет свежих постов за 24 ч (Apify)"
                source_status[name] = {"name": name, "status": "empty", "found": 0, "note": note}
        print(f"[info] {name}: {len(got)} постов", flush=True)
        write_summary(f"- {name}: {len(got)} постов")
        for row in got:
            row["source"] = name
            raw.append(row)
    return raw


# --------------------------------------------------------------------------
# Живая проверка через Google Flights
# --------------------------------------------------------------------------

GOOGLE_CACHE = {}


def fast_flights_available():
    try:
        import fast_flights  # noqa: F401
        return True
    except Exception:
        return False


GF_FAIL_REASON = ""
GF_FAIL_SAMPLE = ""


def _google_flights_json(html_text):
    global GF_FAIL_REASON, GF_FAIL_SAMPLE
    if not html_text:
        GF_FAIL_REASON = "empty"
        return None
    match = re.search(r'<script[^>]*class="[^"]*ds:1[^"]*"[^>]*>([\s\S]*?)</script>', html_text, re.I)
    js = match.group(1) if match else ""
    if not js:
        idx = html_text.find("key: 'ds:1'")
        if idx < 0:
            idx = html_text.find('key: "ds:1"')
        if idx >= 0:
            js = html_text[idx : idx + 200000]
    if not js:
        GF_FAIL_REASON = "unsupported" if len(html_text) < 300000 else "no_ds1"
        return None
    data_idx = js.find("data:")
    if data_idx < 0:
        GF_FAIL_REASON = "no_data"
        return None
    text = js[data_idx + 5 :].lstrip()
    try:
        payload, _ = json.JSONDecoder().raw_decode(text)
    except Exception:
        GF_FAIL_REASON = "bad_json"
        return None
    if isinstance(payload, list) and len(payload) < 5:
        blob = json.dumps(payload)
        GF_FAIL_REASON = "error_response" if "ErrorResponse" in blob else "short_payload"
        GF_FAIL_SAMPLE = blob[:260]
        return payload
    GF_FAIL_REASON = ""
    return payload


def _extract_numeric_price(value):
    if isinstance(value, bool):
        return None
    if isinstance(value, (int, float)):
        number = float(value)
        return number if number > 0 else None
    if isinstance(value, list):
        for item in value:
            price = _extract_numeric_price(item)
            if price:
                return price
    if isinstance(value, dict):
        for item in value.values():
            price = _extract_numeric_price(item)
            if price:
                return price
    return None


def parse_google_flights_html(html_text):
    global GF_FAIL_REASON
    payload = _google_flights_json(html_text)
    if not isinstance(payload, list):
        GF_FAIL_REASON = GF_FAIL_REASON or "no_payload"
        return None
    if len(payload) < 5:
        return None
    entries = []
    for index in (2, 3):
        if len(payload) <= index:
            continue
        block = payload[index]
        if isinstance(block, list) and block and isinstance(block[0], list):
            entries.extend(block[0])
    if not entries:
        GF_FAIL_REASON = "no_entries"
        return None
    best = None
    for entry in entries:
        if not isinstance(entry, list) or len(entry) < 2:
            continue
        flight = entry[0]
        if not isinstance(flight, list) or len(flight) < 3:
            continue
        price = _extract_numeric_price(entry[1])
        if not price:
            continue
        names = flight[1] if isinstance(flight[1], list) else []
        airlines = [str(name) for name in names if name]
        if not airlines and flight[0]:
            airlines = [str(flight[0])]
        segments = flight[2] if isinstance(flight[2], list) else []
        stops = max(0, len(segments) - 1)
        candidate = {
            "price": price,
            "airlines": airlines,
            "stops": stops,
            "direct": stops == 0,
        }
        if best is None or candidate["price"] < best["price"]:
            best = candidate
    if best is None:
        GF_FAIL_REASON = "no_price"
    return best


def _google_flights_page_url(query):
    params = {
        "tfs": query.to_str(),
        "hl": getattr(query, "language", None) or "en-US",
        "curr": getattr(query, "currency", None) or "USD",
        "gl": "US",
    }
    return "https://www.google.com/travel/flights?" + urllib.parse.urlencode(params)


GOOGLE_OPENER = None


def google_opener():
    global GOOGLE_OPENER
    if GOOGLE_OPENER is None:
        jar = http.cookiejar.CookieJar()
        GOOGLE_OPENER = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(jar))
    return GOOGLE_OPENER


def fetch_google_flights_page(query):
    url = _google_flights_page_url(query)
    try:
        html_text = browser_get(url, timeout=45)
        if html_text:
            return html_text
    except Exception as exc:
        print(f"[warn] Google Flights primp {url.split('?')[0]}: {exc}", flush=True)
    try:
        req = urllib.request.Request(
            url,
            headers={
                "User-Agent": UA,
                "Accept-Language": "en-US,en;q=0.9",
                "Accept-Encoding": "gzip",
            },
        )
        with google_opener().open(req, timeout=45) as resp:
            raw = resp.read()
            encoding = (resp.headers.get("Content-Encoding") or "").lower()
            if "gzip" in encoding:
                raw = gzip.decompress(raw)
            html_text = raw.decode("utf-8", "replace")
            if html_text:
                return html_text
    except Exception as exc:
        print(f"[warn] Google Flights page {url.split('?')[0]}: {exc}", flush=True)
    return ""


def google_live_search(origin, destination, dep_date, ret_date, max_price, seat="economy"):
    """Возвращает самый дешёвый живой вариант туда-обратно или None."""
    dep_s = dep_date.isoformat() if isinstance(dep_date, date) else str(dep_date)
    ret_s = ret_date.isoformat() if isinstance(ret_date, date) else str(ret_date)
    key = (origin, destination, dep_s, ret_s, int(max_price), seat)
    if key in GOOGLE_CACHE:
        return GOOGLE_CACHE[key]

    from fast_flights import FlightQuery, Passengers, create_query

    query = create_query(
        flights=[
            FlightQuery(date=dep_s, from_airport=origin, to_airport=destination),
            FlightQuery(date=ret_s, from_airport=destination, to_airport=origin),
        ],
        seat=seat,
        trip="round-trip",
        passengers=Passengers(adults=1),
        language="en-US",
        currency="USD",
        max_price=int(max_price),
    )
    html_text = fetch_google_flights_page(query)
    parsed = parse_google_flights_html(html_text)
    if not parsed:
        return None
    live = {
        "price": float(parsed["price"]),
        "airlines": parsed["airlines"],
        "stops": parsed["stops"],
        "direct": parsed["direct"],
        "booking_url": _google_flights_page_url(query),
    }
    GOOGLE_CACHE[key] = live
    return live


# --------------------------------------------------------------------------
# График цен Google Flights через подписанный GetCalendarGraph (Chrome + CDP)
# --------------------------------------------------------------------------
# Обычные страницы Google Flights при частых запросах отвечают ошибкой
# (ErrorResponse) и дают цены лишь на отдельные даты. Страница поиска умеет
# сама запрашивать подписанный RPC GetCalendarGraph — один запрос отдаёт
# цены сразу на ~60 дней. Подпись делает JS страницы, поэтому открываем
# страницу в Chrome и читаем ответ RPC через DevTools Protocol.

GF_BROWSER_ENV = "GF_BROWSER"


class _GFWebSocket:
    def __init__(self, host, port, path, timeout=15):
        self.sock = socket.create_connection((host, port), timeout=timeout)
        key = base64.b64encode(os.urandom(16)).decode("ascii")
        req = (
            f"GET {path} HTTP/1.1\r\nHost: {host}:{port}\r\nUpgrade: websocket\r\n"
            f"Connection: Upgrade\r\nSec-WebSocket-Key: {key}\r\n"
            "Sec-WebSocket-Version: 13\r\n\r\n"
        )
        self.sock.sendall(req.encode("ascii"))
        buf = b""
        while b"\r\n\r\n" not in buf:
            chunk = self.sock.recv(4096)
            if not chunk:
                raise IOError("ws: соединение закрыто")
            buf += chunk
        head, self.buf = buf.split(b"\r\n\r\n", 1)
        if b" 101 " not in head.split(b"\r\n")[0]:
            raise IOError("ws: рукопожатие отклонено")

    def _read(self, n):
        while len(self.buf) < n:
            chunk = self.sock.recv(65536)
            if not chunk:
                raise IOError("ws: соединение закрыто")
            self.buf += chunk
        out, self.buf = self.buf[:n], self.buf[n:]
        return out

    def _send_frame(self, opcode, data):
        if isinstance(data, str):
            data = data.encode("utf-8")
        hdr = bytearray([0x80 | opcode])
        n = len(data)
        if n < 126:
            hdr.append(0x80 | n)
        elif n < 65536:
            hdr.append(0x80 | 126)
            hdr += struct.pack(">H", n)
        else:
            hdr.append(0x80 | 127)
            hdr += struct.pack(">Q", n)
        mask = os.urandom(4)
        hdr += mask
        masked = bytes(b ^ mask[i % 4] for i, b in enumerate(data))
        self.sock.sendall(bytes(hdr) + masked)

    def send(self, text):
        self._send_frame(0x1, text)

    def recv(self):
        parts = []
        while True:
            b1, b2 = self._read(2)
            fin = b1 & 0x80
            opcode = b1 & 0x0F
            masked = b2 & 0x80
            ln = b2 & 0x7F
            if ln == 126:
                ln = struct.unpack(">H", self._read(2))[0]
            elif ln == 127:
                ln = struct.unpack(">Q", self._read(8))[0]
            mask = self._read(4) if masked else None
            payload = self._read(ln)
            if mask:
                payload = bytes(b ^ mask[i % 4] for i, b in enumerate(payload))
            if opcode == 0x9:
                self._send_frame(0xA, payload)
                continue
            if opcode == 0x8:
                raise IOError("ws: закрыто другой стороной")
            if opcode == 0xA:
                continue
            parts.append(payload)
            if fin or opcode == 0x1:
                return b"".join(parts).decode("utf-8", "replace")

    def close(self):
        try:
            self.sock.close()
        except OSError:
            pass


class _GFCDP:
    """Сессия CDP одной вкладки: ловит запросы и ответы GetCalendarGraph."""

    def __init__(self, ws_url):
        u = urllib.parse.urlparse(ws_url)
        path = u.path + (("?" + u.query) if u.query else "")
        self.ws = _GFWebSocket(u.hostname, u.port, path)
        self._id = 0
        self.reqs = {}
        self.logs = []

    def _on_event(self, method, params):
        if method == "Network.requestWillBeSent":
            url = urllib.parse.unquote((params.get("request") or {}).get("url") or "")
            if "GetCalendarGraph" in url:
                self.reqs.setdefault("GetCalendarGraph", []).append(
                    {"id": params.get("requestId"), "done": False}
                )
            elif "batchexecute" in url or "GetShoppingResults" in url:
                rpc = ""
                if "rpcids=" in url:
                    rpc = url.split("rpcids=", 1)[1].split("&", 1)[0][:60]
                self.logs.append(f"REQ {rpc or url.split('?')[0][-60:]}")
                self.logs = self.logs[-8:]
        elif method == "Network.responseReceived":
            url = urllib.parse.unquote((params.get("response") or {}).get("url") or "")
            if "batchexecute" in url or "GetShoppingResults" in url:
                status = (params.get("response") or {}).get("status")
                self.logs.append(f"RESP {status} {url.split('?')[0][-50:]}")
                self.logs = self.logs[-8:]
        elif method == "Network.loadingFinished":
            rid = params.get("requestId")
            for items in self.reqs.values():
                for item in items:
                    if item["id"] == rid:
                        item["done"] = True
        elif method == "Runtime.exceptionThrown":
            details = params.get("exceptionDetails") or {}
            text = details.get("text") or ""
            exc = (details.get("exception") or {}).get("description") or ""
            self.logs.append(f"EXC {text} {exc}"[:300])
            self.logs = self.logs[-6:]
        elif method == "Log.entryAdded":
            entry = params.get("entry") or {}
            self.logs.append(f"LOG {entry.get('level')}: {entry.get('text')}"[:300])
            self.logs = self.logs[-6:]
        elif method == "Runtime.consoleAPICalled":
            args = params.get("args") or []
            text = " ".join(str(a.get("value") or a.get("description") or "") for a in args)
            self.logs.append(f"CONSOLE {params.get('type')}: {text}"[:300])
            self.logs = self.logs[-6:]

    def call(self, method, params=None, timeout=30):
        self._id += 1
        mid = self._id
        self.ws.send(json.dumps({"id": mid, "method": method, "params": params or {}}))
        deadline = time.monotonic() + timeout
        while True:
            rem = deadline - time.monotonic()
            if rem <= 0:
                raise TimeoutError(method)
            self.ws.sock.settimeout(max(0.05, rem))
            msg = json.loads(self.ws.recv())
            if msg.get("id") == mid:
                if "error" in msg:
                    raise RuntimeError(f"{method}: {msg['error']}")
                return msg.get("result") or {}
            if "method" in msg:
                self._on_event(msg["method"], msg.get("params") or {})

    def close(self):
        self.ws.close()


def _gf_wrb_payload(body):
    for line in (body or "").splitlines():
        line = line.strip()
        if not line.startswith("[["):
            continue
        try:
            rows = json.loads(line)
        except ValueError:
            continue
        for row in rows:
            if not (isinstance(row, list) and len(row) >= 3 and row[0] == "wrb.fr"):
                continue
            if isinstance(row[1], str) and row[1] != "GetCalendarGraph":
                continue
            if row[2] is None:
                status = row[5] if len(row) > 5 else None
                raise RuntimeError(f"ошибка RPC Google: {status}")
            return json.loads(row[2])
    raise RuntimeError("в ответе нет wrb.fr")


def gf_find_chrome():
    cands = []
    env = os.environ.get("CHROME_PATH")
    if env:
        cands.append(env)
    for name in ("google-chrome", "google-chrome-stable", "chromium", "chromium-browser"):
        found = shutil.which(name)
        if found:
            cands.append(found)
    cands += [
        "/usr/bin/google-chrome",
        "/usr/bin/google-chrome-stable",
        "/usr/bin/chromium",
        "/usr/bin/chromium-browser",
    ]
    for path in cands:
        if path and os.path.isfile(path):
            return path
    return None


class GFCalendarBrowser:
    def __init__(self):
        self.proc = None
        self.cdp = None
        self.profile = None

    @staticmethod
    def _free_port():
        s = socket.socket()
        try:
            s.bind(("127.0.0.1", 0))
            return s.getsockname()[1]
        finally:
            s.close()

    def ensure(self):
        if self.cdp is not None and self.proc is not None and self.proc.poll() is None:
            return
        self.close()
        chrome = gf_find_chrome()
        if not chrome:
            raise RuntimeError("Chrome не найден")
        port = self._free_port()
        self.profile = tempfile.mkdtemp(prefix="gf-chrome-")
        args = [
            chrome,
            f"--remote-debugging-port={port}",
            f"--user-data-dir={self.profile}",
            "--no-first-run",
            "--no-default-browser-check",
            "--disable-extensions",
            "--disable-sync",
            "--disable-gpu",
            "--no-sandbox",
            "--disable-dev-shm-usage",
            "--disable-blink-features=AutomationControlled",
            "--window-size=1400,950",
            "--lang=en-US",
            "about:blank",
        ]
        if not os.environ.get("DISPLAY"):
            xvfb = shutil.which("xvfb-run")
            if xvfb:
                args = [xvfb, "-a", "-s", "-screen 0 1400x950x24"] + args
            else:
                args.insert(1, "--headless=new")
        try:
            self.proc = subprocess.Popen(
                args,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                start_new_session=True,
            )
        except OSError as exc:
            self.close()
            raise RuntimeError(f"Chrome не запустился: {exc}")
        page = None
        deadline = time.time() + 20
        while time.time() < deadline:
            try:
                with urllib.request.urlopen(
                    f"http://127.0.0.1:{port}/json/list", timeout=2
                ) as resp:
                    tabs = json.loads(resp.read().decode("utf-8"))
                page = next((t for t in tabs if t.get("type") == "page"), None)
                if page:
                    break
            except Exception:
                pass
            if self.proc.poll() is not None:
                code = self.proc.returncode
                self.close()
                raise RuntimeError(f"Chrome завершился (код {code})")
            time.sleep(0.25)
        if not page:
            self.close()
            raise RuntimeError("CDP Chrome не ответил")
        try:
            self.cdp = _GFCDP(page["webSocketDebuggerUrl"])
            self.cdp.call("Network.enable", timeout=10)
            self.cdp.call("Page.enable", timeout=10)
            self.cdp.call("Runtime.enable", timeout=10)
            self.cdp.call("Log.enable", timeout=10)
        except Exception as exc:
            self.close()
            raise RuntimeError(f"CDP: {exc}")

    def close(self):
        try:
            if self.cdp is not None:
                self.cdp.close()
        except Exception:
            pass
        self.cdp = None
        if self.proc is not None:
            try:
                os.killpg(os.getpgid(self.proc.pid), signal.SIGTERM)
            except Exception:
                try:
                    self.proc.terminate()
                except Exception:
                    pass
            try:
                self.proc.wait(timeout=5)
            except Exception:
                try:
                    os.killpg(os.getpgid(self.proc.pid), signal.SIGKILL)
                except Exception:
                    pass
            self.proc = None
        if self.profile:
            shutil.rmtree(self.profile, ignore_errors=True)
            self.profile = None

    def _eval(self, expr, timeout=10):
        res = self.cdp.call(
            "Runtime.evaluate",
            {"expression": expr, "returnByValue": True, "awaitPromise": True},
            timeout=timeout,
        )
        if res.get("exceptionDetails"):
            raise RuntimeError(f"JS: {res['exceptionDetails'].get('text')}")
        return (res.get("result") or {}).get("value")

    def _wait_js(self, expr, timeout):
        deadline = time.time() + timeout
        while time.time() < deadline:
            try:
                if self._eval(expr, timeout=8):
                    return True
            except Exception:
                pass
            time.sleep(0.25)
        return False

    def _wait_rpc(self, name, since, timeout):
        deadline = time.time() + timeout
        while time.time() < deadline:
            for item in self.cdp.reqs.get(name, [])[since:]:
                if not item["done"]:
                    continue
                try:
                    res = self.cdp.call(
                        "Network.getResponseBody", {"requestId": item["id"]}, timeout=10
                    )
                except Exception:
                    continue
                body = res.get("body") or ""
                if res.get("base64Encoded"):
                    body = base64.b64decode(body).decode("utf-8", "replace")
                if body:
                    return body
            time.sleep(0.2)
            try:
                self._eval("1", timeout=5)
            except Exception:
                pass
        return None

    def _click_price_graph(self):
        return self._eval("""(() => {
          const re = /price graph/i;
          const nodes = document.querySelectorAll("button, [role='button'], [aria-label], [data-tooltip]");
          for (const e of nodes) {
            const text = [
              e.innerText || "",
              e.getAttribute("aria-label") || "",
              e.getAttribute("data-tooltip") || "",
              e.getAttribute("title") || ""
            ].join(" ");
            if (re.test(text)) {
              e.click();
              return text.trim().slice(0, 80);
            }
          }
          return "";
        })()""", timeout=8) or ""

    def _page_info(self):
        try:
            return self._eval("""(() => {
              const t = (document.body && document.body.innerText) || "";
              const labels = [...document.querySelectorAll("button, [role='button'], [aria-label]")]
                .map(e => (e.innerText || e.getAttribute("aria-label") || "").trim())
                .filter(s => /price|graph|date grid|cheap/i.test(s))
                .slice(0, 15);
              return (document.title || "") + " @ " + location.href +
                " :: text=" + t.replace(/\\s+/g, " ").slice(0, 420) +
                " :: labels=" + labels.join(" | ").slice(0, 300) +
                " :: logs=" + JSON.stringify(window.__gfLogs || []);
            })()""", timeout=8)
        except Exception as exc:
            return f"eval error {exc}"

    def calendar_graph(self, page_url):
        self.ensure()
        since = len(self.cdp.reqs.get("GetCalendarGraph", []))
        res = self.cdp.call("Page.navigate", {"url": page_url}, timeout=25)
        if res.get("errorText"):
            raise RuntimeError(f"навигация: {res['errorText']}")
        body = None
        deadline = time.time() + 40
        while time.time() < deadline and not body:
            clicked = self._click_price_graph()
            if clicked:
                body = self._wait_rpc("GetCalendarGraph", since, 5)
                if body:
                    break
            else:
                try:
                    self._eval("1", timeout=5)
                except Exception:
                    pass
                time.sleep(0.8)
        if not body:
            logs = " ;; ".join(self.cdp.logs[-4:])
            raise RuntimeError(f"нет ответа GetCalendarGraph: {self._page_info()} :: {logs}")
        payload = _gf_wrb_payload(body)
        cal = payload[1] if isinstance(payload, list) and len(payload) > 1 else None
        out = {}
        for entry in cal or []:
            if not (isinstance(entry, list) and len(entry) >= 3):
                continue
            day = entry[0]
            if not (isinstance(day, str) and len(day) == 10):
                continue
            price = None
            try:
                price = entry[2][0][1]
            except (IndexError, TypeError):
                price = None
            if isinstance(price, bool) or not isinstance(price, (int, float)):
                price = _extract_numeric_price(entry[2])
            if isinstance(price, (int, float)) and price > 0:
                out[day] = float(price)
        if not out:
            raise RuntimeError("график цен пуст")
        return out


GF_BROWSER_SESSION = None


def gf_browser_enabled():
    return os.environ.get(GF_BROWSER_ENV, "1").strip().lower() not in (
        "0",
        "false",
        "no",
        "off",
    )


def gf_browser_session():
    global GF_BROWSER_SESSION
    if not gf_browser_enabled():
        return None
    if GF_BROWSER_SESSION is None:
        GF_BROWSER_SESSION = GFCalendarBrowser()
    return GF_BROWSER_SESSION


def close_gf_browser():
    global GF_BROWSER_SESSION
    if GF_BROWSER_SESSION is not None:
        GF_BROWSER_SESSION.close()
        GF_BROWSER_SESSION = None


def calendar_graph_prices(session, origin, destination, dep_date, ret_date):
    from fast_flights import FlightQuery, Passengers, create_query

    query = create_query(
        flights=[
            FlightQuery(date=dep_date.isoformat(), from_airport=origin, to_airport=destination),
            FlightQuery(date=ret_date.isoformat(), from_airport=destination, to_airport=origin),
        ],
        seat="economy",
        trip="round-trip",
        passengers=Passengers(adults=1),
        language="en-US",
        currency="USD",
    )
    params = {
        "tfs": query.to_str(),
        "tfu": "EgQIABABIgA",
        "hl": "en",
        "curr": "USD",
        "gl": "US",
    }
    url = "https://www.google.com/travel/flights/search?" + urllib.parse.urlencode(params)
    return session.calendar_graph(url)


EXPLORE_DESTINATIONS = [
    ("JFK", "New York", "USA", "us"),
    ("LAX", "Los Angeles", "USA", "us"),
    ("LAS", "Las Vegas", "USA", "us"),
    ("DEN", "Denver", "USA", "us"),
    ("MSY", "New Orleans", "USA", "us"),
    ("SJU", "San Juan", "Puerto Rico", "caribbean_latam"),
    ("CUN", "Cancún", "Mexico", "caribbean_latam"),
    ("PUJ", "Punta Cana", "Dominican Republic", "caribbean_latam"),
    ("SJO", "San José", "Costa Rica", "caribbean_latam"),
    ("BOG", "Bogotá", "Colombia", "caribbean_latam"),
    ("LIM", "Lima", "Peru", "caribbean_latam"),
    ("LHR", "London", "United Kingdom", "europe"),
    ("CDG", "Paris", "France", "europe"),
    ("MAD", "Madrid", "Spain", "europe"),
    ("BCN", "Barcelona", "Spain", "europe"),
    ("FCO", "Rome", "Italy", "europe"),
    ("LIS", "Lisbon", "Portugal", "europe"),
    ("DUB", "Dublin", "Ireland", "europe"),
]


def inconvenience(dep_date, ret_date, local_now):
    days_until = (dep_date - local_now.date()).days
    nights = (ret_date - dep_date).days
    reasons = []
    if 0 <= days_until <= 7:
        if days_until == 0:
            reasons.append("вылет сегодня")
        elif days_until == 1:
            reasons.append("вылет завтра")
        else:
            reasons.append(f"вылет через {days_until} дн.")
    if nights <= 2:
        reasons.append("короткая поездка: 1–2 ночи" if nights == 2 else "всего 1 ночь")
    return bool(reasons), "; ".join(reasons)


def month_start_after(day, months=1):
    total = day.year * 12 + (day.month - 1) + months
    return date(total // 12, total % 12 + 1, 1)


def fetch_google_flights_explore(now, local_now):
    if not fast_flights_available():
        return [], {
            "name": "Google Flights Explore",
            "status": "error",
            "found": 0,
            "note": "не установлен fast-flights",
        }
    today = local_now.date()
    # Фиксированные даты на 11–18 число следующих двух месяцев: так один и тот же
    # вариант не «переезжает» каждый день и не присылается повторно.
    first = month_start_after(today, 1)
    second = month_start_after(today, 2)
    windows = [
        (first + timedelta(days=10), first + timedelta(days=17)),
        (second + timedelta(days=10), second + timedelta(days=17)),
    ]
    deals = []
    failures = 0
    stop = False
    deadline = time.time() + 420  # не даём Google-скану растянуть весь workflow
    for origin in ("MCO", "MIA"):
        if stop or time.time() > deadline:
            break
        for dest, city, country, region in EXPLORE_DESTINATIONS:
            if stop or time.time() > deadline:
                break
            for dep_date, ret_date in windows:
                if time.time() > deadline:
                    break
                try:
                    live = google_live_search(origin, dest, dep_date, ret_date, MAX_CAPS[region])
                    failures = 0
                except Exception as exc:
                    failures += 1
                    print(f"[warn] Google Flights {origin}-{dest}: {exc}", flush=True)
                    if failures >= 4:
                        stop = True
                        break
                    continue
                if not live:
                    continue
                if live["price"] > MAX_CAPS[region]:
                    continue
                bad, reason = inconvenience(dep_date, ret_date, local_now)
                airline = ", ".join(live["airlines"][:3]) or "Авиакомпания не указана"
                deals.append(
                    {
                        "origin": origin,
                        "origin_city": ORIGIN_CITIES[origin],
                        "destination": dest,
                        "destination_city": city,
                        "destination_country": country,
                        "region": region,
                        "airline": airline,
                        "price_usd": live["price"],
                        "depart_date": dep_date.isoformat(),
                        "return_date": ret_date.isoformat(),
                        "nights": (ret_date - dep_date).days,
                        "stops": live["stops"],
                        "direct": live["direct"],
                        "mistake": False,
                        "inconvenient_dates": bad,
                        "inconvenient_reason": reason,
                        "url": live["booking_url"],
                        "booking_url": live["booking_url"],
                        "source": "Google Flights Explore",
                        "sources": ["Google Flights Explore"],
                        "price_source": "Google Flights",
                        "price_checked_at": now.isoformat(),
                        "passes_threshold": live["price"] <= DEFAULT_THRESHOLDS[region],
                    }
                )
    status = "ok" if deals else "empty"
    note = f"{len(deals)} вариантов" if deals else "подходящих цен не найдено"
    if stop:
        status = "error"
        note = "Google ограничил частые запросы"
    elif time.time() > deadline:
        status = "ok" if deals else "empty"
        note = "частичный скан: лимит времени"
    return deals, {"name": "Google Flights Explore", "status": status, "found": len(deals), "note": note}


# --------------------------------------------------------------------------
# Разбор предложений из RSS/страниц
# --------------------------------------------------------------------------

ARTICLE_CACHE = {}


def get_article(url):
    if not url:
        return ""
    if url in ARTICLE_CACHE:
        return ARTICLE_CACHE[url]
    text = http_get(url, timeout=25, retries=0) or ""
    ARTICLE_CACHE[url] = text
    return text


def find_referral(raw_html):
    if not raw_html:
        return None
    candidates = re.findall(r'https?://[^\s"\'<>]+', raw_html)
    for raw in candidates:
        raw = html.unescape(raw)
        if "origin=" not in raw or "destination=" not in raw:
            continue
        try:
            query = urllib.parse.urlparse(raw).query
            params = urllib.parse.parse_qs(query)
        except Exception:
            continue
        origin = (params.get("origin") or [""])[0].upper()
        destination = (params.get("destination") or [""])[0].upper()
        outbound = (params.get("outboundDate") or [""])[0][:10]
        inbound = (params.get("inboundDate") or [""])[0][:10]
        if origin in ORIGIN_CITIES and destination in AIRPORT_META and outbound and inbound:
            return {
                "origin": origin,
                "destination": destination,
                "dep": outbound,
                "ret": inbound,
                "url": raw,
            }
    return None


def extract_airline(title, article_text, live_airlines):
    if live_airlines:
        return ", ".join(live_airlines[:3])
    # AIRLINES: United Airlines (в статьях Secret Flying)
    m = re.search(r"\bAIRLINES?:\s*([^\[]{2,80})", article_text or "", re.I)
    if m:
        name = re.split(r"\b(?:STOPS|DATES|Example dates|GO TO DEAL|DEPART|ARRIVE)\b", m.group(1), 1)[0]
        name = re.sub(r"^(?:⚠️|🔥|😲|SUMMER|LAST MINUTE|ERROR FARE|MISTAKE FARE|CRAZY HOT)[:\s-]*", "", name.strip(), flags=re.I).strip(" -–|")
        if name and name.lower() not in ("summer", "last minute", "error fare", "mistake fare"):
            return name
    m = re.match(r"^\s*([^:]{2,60}):", title or "")
    if m:
        name = m.group(1).strip()
        name = re.sub(r"^(?:⚠️|🔥|😲|SUMMER|LAST MINUTE|ERROR FARE|MISTAKE FARE|CRAZY HOT)[:\s-]*", "", name, flags=re.I).strip(" -–|")
        if name and name.lower() not in (
            "summer", "last minute", "error fare", "mistake fare", "deal", "update", "alert", "flight deal",
        ) and not re.search(r"\b(?:from|to|roundtrip|one-way)\b", name, re.I):
            return name
    return "Авиакомпания не указана"


def extract_stops(article_text, title, destination, live_stops=None):
    if live_stops is not None:
        return live_stops
    blob = f"{title} {article_text or ''}"
    if re.search(r"\bnon[-\s]?stop\b|\bnonstop\b|\bdirect\b", blob[:1500], re.I):
        return 0
    m = re.search(r"Sample\s+Routing:?\s*(.{0,160})", article_text or "", re.I)
    if m and destination:
        codes = re.findall(r"\b([A-Z]{3})\b", m.group(1))
        try:
            idx = codes.index(destination)
            if idx >= 1:
                return max(0, idx - 1)
        except ValueError:
            pass
    m = re.search(r"\b(\d+)\s+stop", blob[:2000], re.I)
    if m:
        return int(m.group(1))
    return None


def parse_mistake(text):
    text = text or ""
    if re.search(
        r"error\s*fare|mistake\s*fare|price\s*error|pricing\s*error|glitch\s*fare|fuel\s*dump|\bglitch\b",
        text,
        re.I,
    ):
        return True
    return "⚠️" in text[:300]


def parse_roundtrip(text):
    low = (text or "").lower()
    if re.search(r"\bone[-\s]?way\b", low) and not re.search(r"round[-\s]?trip|\broundtrip\b|\brt\b", low):
        return False
    return bool(re.search(r"round[-\s]?trip|\broundtrip\b|\brt\b", low))


def parse_article_parts(raw_html, article_text, title, now_date, published):
    origin = ""
    destination = ""
    dep = ret = None
    referral = find_referral(raw_html)
    if referral:
        origin = referral["origin"]
        destination = referral["destination"]
        try:
            dep = date.fromisoformat(referral["dep"])
            ret = date.fromisoformat(referral["ret"])
        except Exception:
            dep = ret = None

    m = re.search(r"\bOrigin:\s*([A-Z]{3})\b", article_text or "")
    if m and m.group(1) in ORIGIN_CITIES:
        origin = m.group(1)
    m = re.search(r"\bDestination:\s*([A-Z]{3})\b", article_text or "")
    if m and m.group(1) in AIRPORT_META:
        destination = m.group(1)

    origins = [origin] if origin in ORIGIN_CITIES else resolve_origins(title + " " + (article_text or "")[:600])
    if not origin and origins:
        origin = origins[0]
    if not destination:
        destination = resolve_destination(title + " " + (article_text or "")[:1200], origins)
    if dep is None or ret is None:
        dep, ret = parse_dates_from_text(article_text or title, now_date, published)
    return origin, destination, dep, ret, referral


def evaluate_item(row, now, local_now, source_status):
    title = row.get("title") or ""
    text_hint = row.get("text") or ""
    link = row.get("link") or ""
    if not title or not link:
        return None
    published = row.get("published")
    if published and (published > now + timedelta(hours=1) or now - published > timedelta(hours=WINDOW_HOURS)):
        return None

    extra = row.get("extra") or {}
    blob_hint = f"{title} {text_hint[:1500]}"
    if not extra.get("prebuilt"):
        if not resolve_origins(blob_hint):
            return None
        if extract_price_usd(blob_hint) is None:
            return None

    is_social = row.get("source") in SOCIAL_SOURCES
    if is_social and any(host in link.lower() for host in SOCIAL_HOSTS):
        raw_html = ""
    else:
        raw_html = get_article(link)
    fetched_text = strip_html(raw_html)[:MAX_ARTICLE_CHARS] if raw_html else ""
    if is_social:
        article_text = (text_hint + " " + fetched_text).strip() if fetched_text else text_hint
    else:
        article_text = fetched_text if raw_html else text_hint
    if not article_text and not extra.get("prebuilt"):
        return None
    if published is None:
        published = parse_published_from_html(raw_html, article_text, link)
    if published and (published > now + timedelta(hours=1) or now - published > timedelta(hours=WINDOW_HOURS)):
        return None
    # Если дата публикации так и не нашлась, не рискуем показывать старый пост.
    if published is None and not extra.get("prebuilt"):
        return None

    full_blob = f"{title} {article_text}"
    if row.get("source") == "Travelzoo" and not re.search(r"flight|airfare|air fare", full_blob, re.I):
        return None
    if not parse_roundtrip(full_blob):
        return None

    if extra.get("prebuilt"):
        origin = (extra.get("origin") or "").upper()
        destination = (extra.get("destination") or "").upper()
        dep = date.fromisoformat(extra["dep"])
        ret = date.fromisoformat(extra["ret"])
        referral = None
    else:
        origin, destination, dep, ret, referral = parse_article_parts(
            raw_html, article_text, title, local_now.date(), published
        )

    if origin not in ORIGIN_CITIES:
        return None
    if not destination or destination not in AIRPORT_META:
        return None
    meta = airport_info(destination)
    region = meta.get("region")
    if region not in ALLOWED_REGIONS:
        return None
    if not dep or not ret or ret <= dep or dep < local_now.date():
        return None

    posted_price = None
    if extra.get("prebuilt"):
        posted_price = float(extra.get("price") or 0) or None
    if not posted_price:
        posted_price = extract_price_usd(title) or extract_price_usd(article_text[:900])
    if not posted_price:
        return None

    mistake = parse_mistake(title)
    cap = MISTAKE_CAP if mistake else MAX_CAPS[region]
    live = None
    try:
        live = google_live_search(origin, destination, dep, ret, cap)
    except Exception as exc:
        print(f"[warn] live-проверка {origin}-{destination}: {exc}", flush=True)

    live_airlines = []
    live_stops = None
    booking_url = None
    price_source = ""
    final_price = None
    if live:
        final_price = float(live["price"])
        if not mistake and final_price > posted_price * 1.40:
            # Цена ушла: в живой выдаче уже существенно дороже поста.
            return None
        if final_price > cap:
            return None
        live_airlines = live.get("airlines") or []
        live_stops = live.get("stops")
        booking_url = live.get("booking_url")
        price_source = "Google Flights"
    else:
        # Запасной вариант: страница источника только что загружена и всё ещё
        # показывает ту же цену. Это не бронь, но защищает от совсем старых постов.
        if not article_text:
            return None
        article_price = extract_price_usd(title + " " + article_text[:900])
        if not article_price or abs(article_price - posted_price) > max(12.0, posted_price * 0.15):
            return None
        if posted_price > cap:
            return None
        final_price = float(posted_price)
        booking_url = (referral or {}).get("url") or link
        price_source = "страница источника"

    if final_price is None:
        return None
    if final_price > cap:
        return None

    bad, reason = inconvenience(dep, ret, local_now)
    airline = extract_airline(title, article_text, live_airlines)
    airline = re.sub(r"^(?:⚠️|🔥|😲)\s*", "", airline).strip()
    # Если в заголовке ошибка/мисфейр, но в живой выдаче обычная цена — не считаем мисфейром.
    if mistake and live and final_price > posted_price * 1.40:
        mistake = False
    stops = extract_stops(article_text, title, destination, live_stops)
    source_name = row.get("source") or "Источник"

    return {
        "origin": origin,
        "origin_city": ORIGIN_CITIES[origin],
        "destination": destination,
        "destination_city": meta.get("city") or destination,
        "destination_country": meta.get("country") or "",
        "region": region,
        "airline": airline,
        "price_usd": final_price,
        "depart_date": dep.isoformat(),
        "return_date": ret.isoformat(),
        "nights": (ret - dep).days,
        "stops": stops,
        "direct": (stops == 0) if stops is not None else None,
        "mistake": mistake,
        "inconvenient_dates": bad,
        "inconvenient_reason": reason,
        "url": link,
        "booking_url": booking_url or link,
        "source": source_name,
        "sources": [source_name],
        "price_source": price_source or "источник",
        "price_checked_at": now.isoformat(),
        "passes_threshold": mistake or final_price <= DEFAULT_THRESHOLDS[region],
    }


def dedupe_deals(deals):
    """Одно предложение из разных источников — один раз, с лучшей ценой и ссылкой."""
    merged = {}
    for deal in deals:
        key = (
            deal.get("origin"),
            deal.get("destination"),
            deal.get("depart_date"),
            deal.get("return_date"),
        )
        if key not in merged:
            merged[key] = deal
            continue
        old = merged[key]
        old_sources = list(old.get("sources") or ([old.get("source")] if old.get("source") else []))
        new_sources = list(deal.get("sources") or ([deal.get("source")] if deal.get("source") else []))
        all_sources = sorted(set(old_sources + new_sources))
        is_mistake = bool(old.get("mistake") or deal.get("mistake"))
        if deal.get("price_usd", 1e9) < old.get("price_usd", 1e9):
            deal["sources"] = all_sources
            deal["mistake"] = is_mistake
            merged[key] = deal
        else:
            old["sources"] = all_sources
            old["mistake"] = is_mistake
    out = list(merged.values())
    out.sort(key=lambda d: (0 if d.get("mistake") else 1, d.get("price_usd") or 1e9))
    return out[:MAX_DEALS]


# --------------------------------------------------------------------------
# Отели: Google Hotels + Booking.com + Expedia + Hotels.com
# --------------------------------------------------------------------------

PRIMP_CLIENT = None
WARMED_DOMAINS = set()


def warm_up_domain(url):
    parsed = urllib.parse.urlparse(url)
    host = parsed.netloc
    if not host or host in WARMED_DOMAINS:
        return
    WARMED_DOMAINS.add(host)
    try:
        browser_get(f"{parsed.scheme}://{host}/", None)
    except Exception:
        pass

HOTEL_STOP_WORDS = {
    "hotel", "resort", "spa", "the", "and", "by", "all", "inclusive", "adults", "only",
    "at", "de", "la", "el", "los", "las", "a", "an", "of", "on", "in", "with", "suites",
    "suite", "inn", "collection", "autograph", "curio",
}


def browser_get(url, params=None, timeout=30):
    """Chrome-подобный запрос через primp (уже ставится вместе с fast-flights)."""
    global PRIMP_CLIENT
    try:
        from primp import Client

        if PRIMP_CLIENT is None:
            PRIMP_CLIENT = Client(
                impersonate="chrome_145",
                impersonate_os="macos",
                referer=True,
                cookie_store=True,
                timeout=30,
            )
        if params:
            params = {str(key): str(value) for key, value in params.items()}
        response = PRIMP_CLIENT.get(url, params=params)
        return response.text
    except Exception as exc:
        print(f"[warn] primp не сработал для {url}: {exc}", flush=True)
        if params:
            sep = "&" if "?" in url else "?"
            url = url + sep + urllib.parse.urlencode(params)
        return http_get(url, timeout=timeout, retries=0)


def _read_varint(data, pos):
    value = 0
    shift = 0
    while pos < len(data):
        byte = data[pos]
        pos += 1
        value |= (byte & 0x7F) << shift
        if not (byte & 0x80):
            return value, pos
        shift += 7
        if shift > 28:
            return None, pos
    return None, pos


def _encode_varint(value):
    out = []
    while value > 0x7F:
        out.append((value & 0x7F) | 0x80)
        value >>= 7
    out.append(value)
    return bytes(out)


def _find_date_fields(data):
    """Ищет в protobuf-ts Google Hotels пары дат вида (year, month, day)."""
    fields = []
    i = 0
    while i < len(data) - 2:
        if data[i] == 0x08:
            year, pos = _read_varint(data, i + 1)
            if year and 2020 <= year <= 2035 and pos < len(data) and data[pos] == 0x10:
                month, pos2 = _read_varint(data, pos + 1)
                if month and 1 <= month <= 12 and pos2 < len(data) and data[pos2] == 0x18:
                    day, pos3 = _read_varint(data, pos2 + 1)
                    if day and 1 <= day <= 31:
                        fields.append((i, pos3, year, month, day))
                        i = pos3
                        continue
        i += 1
    return fields


def _b64url_decode(value):
    value = (value or "").strip()
    padding = "=" * ((4 - len(value) % 4) % 4)
    return base64.urlsafe_b64decode(value + padding)


def _b64url_encode(data):
    return base64.urlsafe_b64encode(data).decode("ascii").rstrip("=")


class TsLinkParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.candidates = []

    def handle_starttag(self, tag, attrs):
        if tag not in ("a", "link"):
            return
        for key, value in attrs:
            if key in ("href", "src") and value and "ts=" in value:
                try:
                    url = urllib.parse.urljoin("https://www.google.com", html.unescape(value))
                    params = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)
                    for candidate in params.get("ts", []):
                        if candidate:
                            self.candidates.append(candidate)
                except Exception:
                    continue


def extract_google_hotel_ts(html_text):
    if not html_text:
        return None
    candidates = []
    parser = TsLinkParser()
    try:
        parser.feed(html_text)
    except Exception:
        pass
    candidates.extend(parser.candidates)
    candidates.extend(re.findall(r"ts(?:=|%3D)([A-Za-z0-9_\-]+)", html_text))
    for candidate in candidates:
        try:
            data = _b64url_decode(candidate)
            fields = _find_date_fields(data)
            if len(fields) >= 2:
                return candidate
        except Exception:
            continue
    if candidates:
        sample = []
        for candidate in candidates[:3]:
            try:
                sample.append((len(candidate), len(_b64url_decode(candidate)), len(_find_date_fields(_b64url_decode(candidate)))))
            except Exception as exc:
                sample.append((len(candidate), f"decode error: {exc}"))
        print(f"[warn] Google Hotels: ts candidates={len(candidates)}, sample={sample}", flush=True)
    else:
        print(
            f"[warn] Google Hotels: ts не найден в ссылках (href_ts={len(parser.candidates)}, "
            f"&ts= {'&ts=' in html_text}, ts%3D={'ts%3D' in html_text})",
            flush=True,
        )
        idx = html_text.find("qs=")
        if idx >= 0:
            print(f"[warn] Google Hotels: qs snippet: {html_text[max(0, idx - 160):idx + 280]!r}", flush=True)
        idx = html_text.find('aria-label="Prices starting from')
        if idx >= 0:
            print(f"[warn] Google Hotels: price snippet: {html_text[max(0, idx - 80):idx + 420]!r}", flush=True)
    return None


def set_google_hotel_ts_dates(ts, checkin, checkout):
    try:
        data = _b64url_decode(ts)
    except Exception:
        return None
    fields = _find_date_fields(data)
    if len(fields) < 2:
        return None
    first, second = fields[0], fields[1]
    d1 = (
        b"\x08" + _encode_varint(checkin.year)
        + b"\x10" + _encode_varint(checkin.month)
        + b"\x18" + _encode_varint(checkin.day)
    )
    d2 = (
        b"\x08" + _encode_varint(checkout.year)
        + b"\x10" + _encode_varint(checkout.month)
        + b"\x18" + _encode_varint(checkout.day)
    )
    out = data[: first[0]] + d1 + data[first[1] : second[0]] + d2 + data[second[1] :]
    return _b64url_encode(out)


class HotelAnchorParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.items = []

    def handle_starttag(self, tag, attrs):
        if tag != "a":
            return
        item = dict(attrs)
        label = item.get("aria-label") or ""
        if label.startswith("Prices starting from"):
            self.items.append((label, item.get("href") or ""))


def parse_google_hotels_html(html_text, dest, checkin, checkout):
    parser = HotelAnchorParser()
    try:
        parser.feed(html_text or "")
    except Exception:
        return []
    nights = (checkout - checkin).days
    out = {}
    pattern = re.compile(
        r"Prices starting from \$([\d,]+(?:\.\d+)?),\s*(.+?)\s+"
        r"(?:(GREAT DEAL|DEAL)\s+)?(\d{1,2})%\s+less than usual",
        re.I,
    )
    for label, href in parser.items:
        match = pattern.match(label)
        if not match:
            continue
        price = to_num(match.group(1))
        name = html.unescape(match.group(2) or "").strip()
        pct = float(match.group(4) or 0)
        if not price or price < 15 or pct < MIN_HOTEL_DISCOUNT_PCT or pct >= 100 or not name:
            continue
        usual = price / (1.0 - pct / 100.0)
        url = urllib.parse.urljoin("https://www.google.com", html.unescape(href)) if href else ""
        key = "|".join(sorted(hotel_name_tokens(name, dest["city"])))
        item = {
            "name": name,
            "price_per_night": float(price),
            "price_total": float(price) * nights,
            "usual_price_per_night": round(usual, 2),
            "discount_pct": round(pct),
            "label": (match.group(3) or "").upper() or ("GREAT DEAL" if pct >= 30 else "DEAL"),
            "url": url,
            "source": "Google Hotels",
            "usual_basis": "Google Hotels: обычная цена",
        }
        if key not in out or item["price_per_night"] < out[key]["price_per_night"]:
            out[key] = item
    return list(out.values())


def _dedupe_hotel_items(items, city=""):
    best = {}
    for item in items:
        name = (item.get("name") or "").strip()
        if not name:
            continue
        key = "|".join(sorted(hotel_name_tokens(name, city)))
        if not key:
            key = name.lower()
        old = best.get(key)
        if old is None or item.get("price_per_night", 1e9) < old.get("price_per_night", 1e9):
            best[key] = item
    return list(best.values())


def parse_booking_html(html_text, nights, city=""):
    out = []
    chunks = (html_text or "").split('data-testid="property-card"')[1:]
    for chunk in chunks[:45]:
        m_name = re.search(r'aria-label="([^"]+),\s*Property"', chunk)
        if not m_name:
            continue
        name = html.unescape(m_name.group(1)).strip()
        m_total = re.search(r"Current price \$([\d,]+(?:\.\d+)?)", chunk)
        if not m_total:
            m_total = re.search(
                r'data-testid="price-and-discounted-price"[^>]*>\s*\$([\d,]+(?:\.\d+)?)',
                chunk,
            )
        if not m_total:
            continue
        total = to_num(m_total.group(1))
        if not total or total < 15:
            continue
        href_match = re.search(r'https://www\.booking\.com/hotel/[^"\']+', chunk)
        url = html.unescape(href_match.group(0)) if href_match else ""
        out.append(
            {
                "name": name,
                "price_per_night": round(total / nights, 2),
                "price_total": total,
                "url": url,
                "source": "Booking.com",
            }
        )
    return _dedupe_hotel_items(out, city)


def parse_ota_html(html_text, source, nights, city=""):
    out = []
    chunks = (html_text or "").split('data-stid="lodging-card-responsive"')[1:]
    for chunk in chunks[:45]:
        txt = strip_html(chunk)
        m_name = re.search(r"Photo gallery for ([^<]+)</h3>", chunk)
        if m_name:
            name = strip_html(m_name.group(1))
        else:
            m_name = re.search(r"Photo gallery for (.{3,120}?)(?: Show previous image| A resort|$)", txt)
            if not m_name:
                continue
            name = m_name.group(1).strip()
        name = html.unescape(name).strip()
        m_night = re.search(r"\$([\d,]+(?:\.\d+)?)\s+nightly", txt)
        if not m_night:
            continue
        per_night = to_num(m_night.group(1))
        if not per_night or per_night < 15:
            continue
        m_total = re.search(r"\$([\d,]+(?:\.\d+)?)\s+total", txt)
        total = to_num(m_total.group(1)) if m_total else per_night * nights
        href_match = re.search(r'data-stid="open-hotel-information"[^>]*href="([^"]+)"', chunk)
        if not href_match:
            href_match = re.search(r'href="([^"]+)"[^>]*data-stid="open-hotel-information"', chunk)
        if not href_match:
            href_match = re.search(r'href="(https://www\.(?:expedia|hotels)\.com/[^"]+)"', chunk)
        url = html.unescape(href_match.group(1)) if href_match else ""
        out.append(
            {
                "name": name,
                "price_per_night": float(per_night),
                "price_total": total,
                "url": url,
                "source": source,
            }
        )
    return _dedupe_hotel_items(out, city)


def _google_hotels_url(params):
    return "https://www.google.com/travel/search?" + urllib.parse.urlencode(params)


def google_hotel_prices_url(item_url):
    if not item_url:
        return ""
    try:
        parsed = urllib.parse.urlparse(item_url)
        params = urllib.parse.parse_qs(parsed.query, keep_blank_values=True)
        params["ap"] = ["MAC6AQZwcmljZXM"]  # вкладка «Цены» в карточке Google Hotels
        query = urllib.parse.urlencode(params, doseq=True)
        return urllib.parse.urlunparse(parsed._replace(query=query))
    except Exception:
        return ""


def fix_provider_url(actual_url, source, checkin, checkout):
    try:
        parsed = urllib.parse.urlparse(actual_url)
        params = urllib.parse.parse_qs(parsed.query, keep_blank_values=True)
        if source == "Booking.com":
            params["checkin"] = [checkin.isoformat()]
            params["checkout"] = [checkout.isoformat()]
            params["group_adults"] = [str(HOTEL_GUESTS)]
            params["no_rooms"] = ["1"]
            params["selected_currency"] = ["USD"]
            for key in (
                "show_room", "ext_price_total", "ext_price_tax", "sr_pri_blocks",
                "all_sr_blocks", "highlighted_blocks", "matching_block_id", "srepoch",
                "srpvid", "edgtid", "efpc", "ts", "label", "utm_content", "exrt", "xfc",
                "hca", "req_adults", "group_children", "req_children",
            ):
                params.pop(key, None)
        elif source in ("Expedia", "Hotels.com"):
            params["startDate"] = [checkin.isoformat()]
            params["endDate"] = [checkout.isoformat()]
            params["adults"] = [str(HOTEL_GUESTS)]
            params["currency"] = ["USD"]
            for key in (
                "mpf", "mpj", "mpr", "mpl", "mpe", "mpp", "rateplanid", "mpm", "mpn",
                "mpo", "MDPDTL", "MDPCID", "ct", "utm_content", "utm_term", "ad",
            ):
                params.pop(key, None)
        query = urllib.parse.urlencode(params, doseq=True)
        return urllib.parse.urlunparse(parsed._replace(query=query))
    except Exception:
        return actual_url


def parse_google_hotel_providers(html_text, checkin, checkout):
    """Достаёт живые цены Booking.com / Expedia / Hotels.com из вкладки «Цены» Google Hotels."""
    out = {}
    if not html_text:
        return out
    chunks = re.split(r"<a\s", html_text, flags=re.I)
    for chunk in chunks:
        if "pcurl=" not in chunk:
            continue
        m_url = re.search(r"pcurl=([^&\"']+)", chunk)
        if not m_url:
            continue
        raw_url = html.unescape(m_url.group(1))
        actual_url = urllib.parse.unquote(raw_url)
        if actual_url.startswith("http%3A") or actual_url.startswith("https%3A"):
            actual_url = urllib.parse.unquote(actual_url)
        host = urllib.parse.urlparse(actual_url).netloc.lower()
        if host == "booking.com" or host.endswith(".booking.com"):
            source = "Booking.com"
        elif host == "expedia.com" or host.endswith(".expedia.com"):
            source = "Expedia"
        elif host == "hotels.com" or host.endswith(".hotels.com"):
            source = "Hotels.com"
        else:
            continue
        m_price = re.search(r'class="nDkDDb"[^>]*>\s*\$([\d,]+(?:\.\d+)?)', chunk)
        if not m_price:
            m_price = re.search(r'class="QoBrxc"[^>]*>.*?\$([\d,]+(?:\.\d+)?)', chunk, re.S)
        if not m_price:
            continue
        price = to_num(m_price.group(1))
        if not price or price < 15:
            continue
        actual_url = fix_provider_url(actual_url, source, checkin, checkout)
        old = out.get(source)
        if old is None or price < old["price_per_night"]:
            out[source] = {
                "name": "",
                "price_per_night": float(price),
                "price_total": float(price) * HOTEL_WINDOW_NIGHTS,
                "url": actual_url,
                "source": source,
            }
    return out


CITY_ENTITY_RE = re.compile(r"0x[0-9a-f]{15,16}:0x[0-9a-f]{15,16}")


def extract_google_city_entity(html_text):
    match = CITY_ENTITY_RE.search(html_text or "")
    return match.group(0) if match else ""


def extract_google_city_name(html_text, fallback):
    match = re.search(r"Search for accommodations in (.+?) - Google hotels", html_text or "", re.I)
    if match:
        return html.unescape(strip_html(match.group(1)))
    return fallback


def build_google_hotel_ts(entity, city_name, checkin, checkout):
    """Собирает protobuf-параметр ts для Google Hotels с нужными датами."""
    city_bytes = (city_name or "").encode("utf-8")
    first_part = entity.split(":", 1)[0]
    prefix = b"2#" if len(first_part) == 17 else b"2%"  # 0x + 15 hex digits → 2#
    entity_string = (
        prefix + entity.encode("ascii") + b":" + _encode_varint(len(city_bytes)) + city_bytes
    )
    inner = b"\x12" + _encode_varint(len(entity_string)) + entity_string
    f1 = b"\x0a" + _encode_varint(len(inner)) + inner

    def date_field(day):
        return (
            b"\x08" + _encode_varint(day.year)
            + b"\x10" + _encode_varint(day.month)
            + b"\x18" + _encode_varint(day.day)
        )

    d1 = date_field(checkin)
    d2 = date_field(checkout)
    nested = b"\x0a" + _encode_varint(len(d1)) + d1 + b"\x12" + _encode_varint(len(d2)) + d2 + b"\x18\x01"
    f2 = (
        b"\x12" + _encode_varint(2 + len(nested) + 4)
        + b"\x12" + _encode_varint(len(nested)) + nested
        + b"\x32\x02\x10\x00"
    )
    f5 = b"\x2a\x07\x0a\x05\x3a\x03USD"
    f3 = b"\x1a" + _encode_varint(len(f1) + len(f2) + len(f5)) + f1 + f2 + f5
    data = bytes([8, 1, 0x12, 10, 0x0a, 2, 8, 3, 0x0a, 2, 8, 3, 0x10, 0]) + f3
    return _b64url_encode(data)


def fetch_google_hotels(dest, checkin, checkout, state):
    query = f"hotels in {dest['search']}"
    cache = state.setdefault("hotel_ts_cache", {})
    cached = cache.get(dest["city"])
    if isinstance(cached, dict) and cached.get("entity"):
        entity = cached["entity"]
        city_name = cached.get("name") or dest["city"]
    else:
        entity = ""
        city_name = dest["city"]
        for attempt in range(3):
            page = browser_get(
                "https://www.google.com/travel/search",
                {"q": query, "hl": "en", "curr": "USD", "gl": "US"},
            )
            entity = extract_google_city_entity(page)
            city_name = extract_google_city_name(page, dest["city"])
            if entity:
                break
            time.sleep(1 + attempt)
        if entity:
            cache[dest["city"]] = {"entity": entity, "name": city_name}
        else:
            print(f"[warn] Google Hotels {dest['city']}: не найден entity города", flush=True)
            return []
    ts = build_google_hotel_ts(entity, city_name, checkin, checkout)
    if not ts:
        print(f"[warn] Google Hotels {dest['city']}: не удалось собрать ts", flush=True)
        return []
    params = {
        "q": query,
        "checkin": checkin.isoformat(),
        "checkout": checkout.isoformat(),
        "ts": ts,
        "hl": "en",
        "curr": "USD",
        "gl": "US",
    }
    page = browser_get("https://www.google.com/travel/search", params)
    if not page:
        return []
    items = parse_google_hotels_html(page, dest, checkin, checkout)
    for item in items:
        if not item.get("url"):
            item["url"] = _google_hotels_url(params)
    return items


def fetch_booking_hotels(dest, checkin, checkout):
    url = "https://www.booking.com/searchresults.en-us.html"
    warm_up_domain(url)
    params = {
        "ss": dest["search"],
        "checkin": checkin.isoformat(),
        "checkout": checkout.isoformat(),
        "group_adults": HOTEL_GUESTS,
        "no_rooms": 1,
        "selected_currency": "USD",
    }
    page = browser_get(url, params)
    if not page:
        return []
    if dest.get("city") == "Cancún":
        print(
            f"[debug] Booking {dest['city']}: len={len(page)}, "
            f"card={'data-testid=\"property-card\"' in page}, "
            f"current={'Current price' in page}, "
            f"captcha={'captcha' in page.lower()}, head={strip_html(page)[:220]!r}",
            flush=True,
        )
    items = parse_booking_html(page, (checkout - checkin).days, dest["city"])
    fallback = url + "?" + urllib.parse.urlencode(params)
    for item in items:
        if not item.get("url"):
            item["url"] = fallback
    return items


def fetch_ota_hotels(source, base_url, dest, checkin, checkout):
    warm_up_domain(base_url)
    params = {
        "destination": dest["search"],
        "startDate": checkin.isoformat(),
        "endDate": checkout.isoformat(),
        "adults": HOTEL_GUESTS,
        "currency": "USD",
    }
    page = browser_get(base_url, params)
    if not page:
        return []
    if dest.get("city") == "Cancún":
        print(
            f"[debug] {source} {dest['city']}: len={len(page)}, "
            f"lodging={'data-stid=\"lodging-card-responsive\"' in page}, "
            f"nightly={'nightly' in page}, "
            f"blocked={'captcha' in page.lower() or 'access denied' in page.lower()}, "
            f"head={strip_html(page)[:180]!r}",
            flush=True,
        )
    items = parse_ota_html(page, source, (checkout - checkin).days, dest["city"])
    fallback = base_url + "?" + urllib.parse.urlencode(params)
    for item in items:
        if not item.get("url"):
            item["url"] = fallback
    return items


def normalize_ascii(value):
    return unicodedata.normalize("NFKD", value or "").encode("ascii", "ignore").decode("ascii")


def hotel_name_tokens(name, city=""):
    text = normalize_ascii(name).lower().replace("&", " and ")
    city_words = set(re.findall(r"[a-z0-9]+", normalize_ascii(city).lower()))
    words = re.findall(r"[a-z0-9]+", text)
    tokens = [w for w in words if len(w) > 1 and w not in HOTEL_STOP_WORDS and w not in city_words]
    if not tokens:
        tokens = [w for w in words if len(w) > 1]
    return tokens


def hotel_match_score(a, b, city=""):
    ta = set(hotel_name_tokens(a, city))
    tb = set(hotel_name_tokens(b, city))
    if not ta or not tb:
        return 0.0
    inter = len(ta & tb)
    union = len(ta | tb)
    score = inter / union if union else 0.0
    if ta <= tb or tb <= ta:
        score = max(score, 0.85)
    return score


def hotel_history_key(city, name, checkin, checkout):
    tokens = "".join(sorted(hotel_name_tokens(name, city)))[:80]
    city_key = re.sub(r"[^a-z0-9]+", "", normalize_ascii(city).lower())[:30]
    return f"{city_key}|{tokens}|{checkin.isoformat()}|{checkout.isoformat()}"


def hotel_window(local_date):
    first = month_start_after(local_date, 1)
    second = month_start_after(local_date, 2)
    base = first if local_date.toordinal() % 2 == 0 else second
    checkin = base + timedelta(days=10)
    checkout = checkin + timedelta(days=HOTEL_WINDOW_NIGHTS)
    return checkin, checkout


def init_hotel_source_status():
    return {
        name: {"name": name, "status": "not_run", "found": 0, "note": ""}
        for name in HOTEL_SOURCE_NAMES
    }


def make_hotel_deal(item, dest, checkin, checkout, nights, now, usual, usual_basis):
    price = float(item.get("price_per_night") or 0)
    usual = float(usual or 0)
    if price <= 0 or usual <= 0 or usual <= price:
        return None
    discount = round((1.0 - price / usual) * 100)
    if discount < MIN_HOTEL_DISCOUNT_PCT:
        return None
    source = item.get("source") or "Google Hotels"
    return {
        "key": hotel_history_key(dest["city"], item["name"], checkin, checkout),
        "hotel": item["name"],
        "city": dest["city"],
        "country": dest["country"],
        "region": dest["region"],
        "checkin": checkin.isoformat(),
        "checkout": checkout.isoformat(),
        "nights": nights,
        "guests": HOTEL_GUESTS,
        "price_per_night": round(price, 2),
        "price_total": round(price * nights, 2),
        "usual_price_per_night": round(usual, 2),
        "usual_price_total": round(usual * nights, 2),
        "discount_pct": discount,
        "label": "GREAT DEAL" if discount >= 30 else "DEAL",
        "url": item.get("url") or "",
        "source": source,
        "sources": [source],
        "usual_basis": usual_basis,
        "price_source": source,
        "price_checked_at": now.isoformat(),
    }


def scan_hotels(now, local_now, state):
    status = init_hotel_source_status()
    errors = {name: 0 for name in HOTEL_SOURCE_NAMES}
    checkin, checkout = hotel_window(local_now.date())
    nights = (checkout - checkin).days
    deals = []
    deadline = time.time() + HOTEL_TIME_BUDGET
    partial = False

    for dest in HOTEL_DESTINATIONS:
        if time.time() > deadline:
            partial = True
            break

        google_items = []
        try:
            google_items = fetch_google_hotels(dest, checkin, checkout, state) or []
            status["Google Hotels"]["found"] += len(google_items)
        except Exception as exc:
            errors["Google Hotels"] += 1
            print(f"[warn] отели Google Hotels / {dest['city']}: {exc}", flush=True)

        google_items.sort(
            key=lambda item: (
                -float(item.get("discount_pct") or 0),
                float(item.get("price_per_night") or 1e9),
            )
        )
        checked = google_items[:MAX_HOTEL_DETAILS_PER_CITY]
        rest = google_items[MAX_HOTEL_DETAILS_PER_CITY:]

        for item in checked:
            if time.time() > deadline:
                partial = True
                break
            deal = make_hotel_deal(
                item, dest, checkin, checkout, nights, now,
                item.get("usual_price_per_night"),
                "Google Hotels: обычная цена",
            )
            if not deal:
                continue
            key = hotel_history_key(dest["city"], deal["hotel"], checkin, checkout)
            deal["key"] = key
            try:
                detail_url = google_hotel_prices_url(item.get("url"))
                if detail_url:
                    page = browser_get(detail_url)
                    providers = parse_google_hotel_providers(page, checkin, checkout)
                    for source, provider in providers.items():
                        status[source]["found"] += 1
                        if source not in deal["sources"]:
                            deal["sources"] = sorted(set(deal["sources"] + [source]))
                        if provider["price_per_night"] < deal["price_per_night"]:
                            deal["price_per_night"] = round(provider["price_per_night"], 2)
                            deal["price_total"] = round(provider["price_per_night"] * nights, 2)
                            deal["url"] = provider.get("url") or deal["url"]
                            deal["source"] = source
                            deal["price_source"] = source
                        discount = round(
                            (1.0 - deal["price_per_night"] / deal["usual_price_per_night"]) * 100
                        )
                        deal["discount_pct"] = discount
                        deal["label"] = "GREAT DEAL" if discount >= 30 else "DEAL"
            except Exception as exc:
                errors["Google Hotels"] += 1
                print(f"[warn] цены отеля {deal['hotel']}: {exc}", flush=True)
            if deal["discount_pct"] >= MIN_HOTEL_DISCOUNT_PCT:
                deals.append(deal)

        for item in rest:
            deal = make_hotel_deal(
                item, dest, checkin, checkout, nights, now,
                item.get("usual_price_per_night"),
                "Google Hotels: обычная цена",
            )
            if not deal:
                continue
            key = hotel_history_key(dest["city"], deal["hotel"], checkin, checkout)
            deal["key"] = key
            deals.append(deal)

    # Один отель — одна карточка; источники объединяем, цену берём минимальную.
    merged = {}
    for deal in deals:
        if deal["discount_pct"] < MIN_HOTEL_DISCOUNT_PCT:
            continue
        key = deal["key"]
        old = merged.get(key)
        if old is None:
            merged[key] = deal
            continue
        sources = sorted(set(old.get("sources", []) + deal.get("sources", [])))
        if deal["price_per_night"] < old["price_per_night"]:
            deal["sources"] = sources
            merged[key] = deal
        else:
            old["sources"] = sources
    result = sorted(
        merged.values(),
        key=lambda item: (-item["discount_pct"], item["price_per_night"]),
    )[:MAX_HOTEL_DEALS]

    for name in HOTEL_SOURCE_NAMES:
        found = status[name]["found"]
        if name == "Google Hotels":
            if errors[name] and found == 0:
                status[name] = {
                    "name": name,
                    "status": "error",
                    "found": 0,
                    "note": "источник недоступен",
                }
            elif found > 0:
                note = f"{found} вариантов" + (" · частично" if errors[name] else "")
                status[name] = {"name": name, "status": "ok", "found": found, "note": note}
            elif partial:
                status[name] = {"name": name, "status": "empty", "found": 0, "note": "частичный скан"}
            else:
                status[name] = {"name": name, "status": "empty", "found": 0, "note": "нет данных"}
        else:
            if found > 0:
                status[name] = {
                    "name": name,
                    "status": "ok",
                    "found": found,
                    "note": f"{found} предложений (через Google Hotels)",
                }
            else:
                status[name] = {
                    "name": name,
                    "status": "empty",
                    "found": 0,
                    "note": "нет цен в Google Hotels",
                }

    return result, status


# --------------------------------------------------------------------------
# Chase Ultimate Rewards: award-варианты
# --------------------------------------------------------------------------

AWARD_AIRLINES = {
    "United": {
        "title": "United MileagePlus",
        "url": "https://www.united.com/en/us/award-travel",
        "rates": {
            "economy": {"us": 25000, "caribbean_latam": 40000, "europe": 60000},
            "business": {"us": 50000, "caribbean_latam": 70000, "europe": 120000},
        },
        "basis": "United saver: ориентир по award-таблице",
    },
    "Southwest": {
        "title": "Southwest Rapid Rewards",
        "url": "https://www.southwest.com/air/award-search/",
        "dynamic_cpp": 1.4,
        "rates": {},
        "basis": "Динамический тариф Southwest: ориентир 1.4¢ за поинт",
    },
    "JetBlue": {
        "title": "JetBlue TrueBlue",
        "url": "https://www.jetblue.com/trueblue",
        "dynamic_cpp": 1.3,
        "rates": {},
        "basis": "Динамический тариф TrueBlue: ориентир 1.3¢ за поинт",
    },
    "Aeroplan": {
        "title": "Air Canada Aeroplan",
        "url": "https://www.aircanada.com/aeroplan/redeem/",
        "rates": {
            "economy": {"us": 25000, "caribbean_latam": 45000, "europe": 70000},
            "business": {"us": 50000, "caribbean_latam": 70000, "europe": 120000},
        },
        "basis": "Aeroplan saver: ориентир 35k в одну сторону США–Европа",
    },
    "Virgin Atlantic": {
        "title": "Virgin Atlantic Flying Club",
        "url": "https://www.virginatlantic.com/flying-club",
        "rates": {
            "economy": {"us": 30000, "caribbean_latam": 40000, "europe": 50000},
            "business": {"us": 60000, "caribbean_latam": 70000, "europe": 120000},
        },
        "basis": "Virgin Atlantic saver: ориентир по award-таблице",
    },
    "British Airways": {
        "title": "British Airways Executive Club",
        "url": "https://www.britishairways.com/en-us/executive-club/collecting-avios/reward-flights",
        "rates": {
            "economy": {"us": 25000, "caribbean_latam": 22000, "europe": 50000},
            "business": {"us": 50000, "caribbean_latam": 50000, "europe": 110000},
        },
        "basis": "Avios: ориентир по дистанционной таблице (off-peak)",
    },
    "Flying Blue": {
        "title": "Air France-KLM Flying Blue",
        "url": "https://www.flyingblue.com/en/redeem-miles",
        "rates": {
            "economy": {"us": 30000, "caribbean_latam": 40000, "europe": 50000},
            "business": {"us": 60000, "caribbean_latam": 70000, "europe": 110000},
        },
        "basis": "Flying Blue: ориентир по saver/promo-тарифу",
    },
    "Emirates": {
        "title": "Emirates Skywards",
        "url": "https://www.emirates.com/us/english/skywards/",
        "rates": {
            "economy": {"us": 40000, "caribbean_latam": 55000, "europe": 85000},
            "business": {"us": 80000, "caribbean_latam": 110000, "europe": 180000},
        },
        "basis": "Skywards saver: ориентир по award-таблице",
    },
    "Singapore": {
        "title": "Singapore Airlines KrisFlyer",
        "url": "https://www.singaporeair.com/en_UK/us/krisflyer/",
        "rates": {
            "economy": {"us": 40000, "caribbean_latam": 55000, "europe": 76000},
            "business": {"us": 80000, "caribbean_latam": 110000, "europe": 140000},
        },
        "basis": "KrisFlyer saver: ориентир по партнёрской таблице",
    },
}

AWARD_HOTELS = {
    "Hyatt": {
        "title": "World of Hyatt",
        "url": "https://www.hyatt.com/world-of-hyatt",
        "basis": "World of Hyatt: стандарт категории (ориентир)",
        "brands": [
            (("park hyatt", "alila", "miraval", "impressions"), 30000),
            (("grand hyatt", "andaz", "thompson", "hyatt centric", "destination by hyatt", "unbound", "joie de vivre"), 21000),
            (("hyatt regency", "hyatt zilara", "hyatt ziva", "hyatt vivid"), 15000),
            (("hyatt place", "hyatt house", "caption by hyatt", "hyatt studios"), 8000),
            (("hyatt",), 12000),
        ],
    },
    "Marriott": {
        "title": "Marriott Bonvoy",
        "url": "https://www.marriott.com/loyalty/redeem.mi",
        "basis": "Marriott Bonvoy: динамический тариф, ориентир по классу отеля",
        "brands": [
            (("ritz carlton", "st regis", "jw marriott", "luxury collection", "edition", "w"), 60000),
            (("marriott", "sheraton", "westin", "renaissance", "autograph", "tribute", "le meridien", "gaylord", "delta hotels", "design hotels"), 40000),
            (("courtyard", "residence inn", "fairfield", "four points", "aloft", "moxy", "element", "springhill", "towneplace", "protea"), 30000),
        ],
    },
    "IHG": {
        "title": "IHG One Rewards",
        "url": "https://www.ihg.com/onerewards/",
        "basis": "IHG One Rewards: динамический тариф, ориентир по классу отеля",
        "brands": [
            (("intercontinental", "kimpton", "regent", "six senses", "vignette"), 60000),
            (("holiday inn express", "staybridge", "candlewood", "avid"), 25000),
            (("holiday inn", "crowne plaza", "hotel indigo", "even hotel", "voco"), 35000),
        ],
    },
}

BONUS_PARTNERS = [
    ("british airways", "British Airways"),
    ("virgin atlantic", "Virgin Atlantic"),
    ("aeroplan", "Aeroplan"),
    ("air canada", "Aeroplan"),
    ("flying blue", "Flying Blue"),
    ("air france", "Flying Blue"),
    ("united", "United"),
    ("southwest", "Southwest"),
    ("jetblue", "JetBlue"),
    ("emirates", "Emirates"),
    ("singapore", "Singapore"),
    ("hyatt", "Hyatt"),
    ("marriott", "Marriott"),
    ("ihg", "IHG"),
]

AWARD_CASH_ROUTES = [
    ("MCO", "LHR", "London", "United Kingdom", "europe"),
    ("MIA", "LHR", "London", "United Kingdom", "europe"),
    ("MCO", "CDG", "Paris", "France", "europe"),
    ("MIA", "MAD", "Madrid", "Spain", "europe"),
    ("MCO", "CUN", "Cancún", "Mexico", "caribbean_latam"),
    ("MCO", "SJU", "San Juan", "Puerto Rico", "caribbean_latam"),
]

AWARD_BONUS_URL = "https://frequentmiler.com/current-point-transfer-bonuses/"


def portal_points(cash):
    return int(round(float(cash or 0) * 100.0 / CHASE_PORTAL_CPP))


def award_airline_points(program, region, cabin, cash):
    rates = program.get("rates") or {}
    if rates:
        points = (rates.get(cabin) or {}).get(region)
        return int(points) if points else None
    dynamic = program.get("dynamic_cpp")
    if dynamic and cabin == "economy":
        return max(1000, int(round(float(cash) / (float(dynamic) / 100.0))))
    return None


def award_hotel_points(program, name):
    text = re.sub(r"[^a-z0-9]+", " ", normalize_ascii(name or "").lower()).strip()
    text = " " + text + " "
    for patterns, points in program.get("brands") or []:
        for pattern in patterns:
            if pattern == "w":
                if re.search(r"(^| )w( |$)", text):
                    return points
            elif pattern in text:
                return points
    return None


def bonus_program_for_partner(partner):
    text = (partner or "").lower()
    if "iberia" in text or "aer lingus" in text or "qatar" in text:
        return None
    for needle, program in BONUS_PARTNERS:
        if needle in text:
            return program
    return None


def parse_bonus_date(value):
    text = str(value or "").strip()
    if not text:
        return ""
    match = re.search(r"(\d{1,2})/(\d{1,2})/(\d{2,4})", text)
    if match:
        month, day, year = int(match.group(1)), int(match.group(2)), int(match.group(3))
        if year < 100:
            year += 2000
        try:
            return date(year, month, day).isoformat()
        except Exception:
            pass
    match = re.search(r"\b(\d{5})\b", text)
    if match:
        try:
            return (date(1899, 12, 30) + timedelta(days=int(match.group(1)))).isoformat()
        except Exception:
            pass
    try:
        return date.fromisoformat(text[:10]).isoformat()
    except Exception:
        return ""


def fetch_chase_transfer_bonuses(today):
    try:
        page = http_get(AWARD_BONUS_URL, timeout=30, retries=1)
    except Exception as exc:
        print(f"[warn] бонусы Chase: {exc}", flush=True)
        page = ""
    if not page:
        return [], {"name": "Frequent Miler", "status": "error", "found": 0, "note": "страница бонусов недоступна"}
    start = re.search(r"Current and Upcoming Transfer Bonuses", page, re.I)
    section = page[start.end():] if start else page
    end = re.search(r"Expired Transfer Bonuses", section, re.I)
    if end:
        section = section[:end.start()]
    tables = re.findall(r"<table[\s\S]*?</table>", section, re.I)
    rows = re.findall(r"<tr[\s\S]*?</tr>", tables[0], re.I) if tables else []
    if not rows:
        rows = re.findall(r"<tr[\s\S]*?</tr>", section, re.I)
    if not rows:
        return [], {"name": "Frequent Miler", "status": "error", "found": 0, "note": "не удалось разобрать страницу бонусов"}
    bonuses = {}
    for row in rows:
        cells = re.findall(r"<t[dh][^>]*>([\s\S]*?)</t[dh]>", row, re.I)
        if len(cells) < 5:
            continue
        clean = []
        for cell in cells[:5]:
            text = html.unescape(re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", cell))).strip()
            clean.append(text)
        if clean[0].lower() != "chase ultimate rewards":
            continue
        program = bonus_program_for_partner(clean[1])
        if not program:
            continue
        match = re.search(r"(\d{1,3})\s*%", clean[2])
        if not match:
            continue
        pct = int(match.group(1))
        if pct <= 0 or pct > 150:
            continue
        start_date = parse_bonus_date(clean[3])
        end_date = parse_bonus_date(clean[4])
        today_iso = today.isoformat()
        if end_date and end_date < today_iso:
            continue
        if start_date and start_date > today_iso:
            continue
        old = bonuses.get(program)
        if old is None or pct > old["bonus_pct"]:
            bonuses[program] = {
                "program": program,
                "partner": clean[1],
                "bonus_pct": pct,
                "start_date": start_date,
                "end_date": end_date,
                "url": AWARD_BONUS_URL,
            }
    result = sorted(bonuses.values(), key=lambda item: (-item["bonus_pct"], item["program"]))
    if result:
        return result, {
            "name": "Frequent Miler",
            "status": "ok",
            "found": len(result),
            "note": f"{len(result)} активных бонусов Chase",
        }
    return [], {"name": "Frequent Miler", "status": "empty", "found": 0, "note": "активных бонусов Chase нет"}


def fetch_award_cash_routes(local_now):
    if not fast_flights_available():
        return []
    today = local_now.date()
    first = month_start_after(today, 1)
    dep_date = first + timedelta(days=10)
    ret_date = first + timedelta(days=17)
    rows = []
    failures = 0
    stop = False
    deadline = time.time() + AWARD_CASH_BUDGET
    for origin, dest, city, country, region in AWARD_CASH_ROUTES:
        if stop or time.time() > deadline:
            break
        economy_cap = 2500 if region == "europe" else 2000
        for cabin in ("economy", "business"):
            if stop or time.time() > deadline:
                break
            cap = 9000 if cabin == "business" else economy_cap
            try:
                live = google_live_search(origin, dest, dep_date, ret_date, cap, seat=cabin)
                failures = 0
            except Exception as exc:
                failures += 1
                print(f"[warn] award cash {origin}-{dest} {cabin}: {exc}", flush=True)
                if failures >= 3:
                    stop = True
                continue
            if not live:
                continue
            rows.append(
                {
                    "origin": origin,
                    "destination": dest,
                    "destination_city": city,
                    "destination_country": country,
                    "region": region,
                    "cabin": cabin,
                    "cash_usd": float(live["price"]),
                    "depart_date": dep_date.isoformat(),
                    "return_date": ret_date.isoformat(),
                    "nights": (ret_date - dep_date).days,
                    "airline": ", ".join(live.get("airlines") or []) or "Авиакомпания не указана",
                    "booking_url": live.get("booking_url") or "",
                }
            )
    return rows


def make_flight_award(
    program_key,
    cash,
    origin,
    destination,
    city,
    country,
    region,
    dep_date,
    ret_date,
    cabin,
    nights,
    airline,
    cash_url,
    bonus,
    checked_at,
):
    program = AWARD_AIRLINES.get(program_key)
    if not program:
        return None
    cash = float(cash or 0)
    if cash <= 0:
        return None
    points = award_airline_points(program, region, cabin, cash)
    if not points:
        return None
    base_cpp = cash / points * 100.0
    bonus_pct = int((bonus or {}).get("bonus_pct") or 0)
    cpp = base_cpp * (1.0 + bonus_pct / 100.0)
    if round(cpp, 2) <= CHASE_PORTAL_CPP:
        return None
    return {
        "key": f"flight|{program_key}|{cabin}|{origin}|{destination}|{dep_date}|{ret_date}",
        "kind": "flight",
        "program": program_key,
        "program_name": program["title"],
        "cabin": cabin,
        "cabin_label": "Бизнес" if cabin == "business" else "Эконом",
        "airline": airline or "",
        "origin": origin,
        "origin_city": ORIGIN_CITIES.get(origin, ""),
        "destination": destination,
        "destination_city": city or destination,
        "destination_country": country or "",
        "region": region,
        "depart_date": dep_date,
        "return_date": ret_date,
        "nights": nights,
        "cash_usd": round(cash, 2),
        "points": int(points),
        "portal_points": portal_points(cash),
        "cpp": round(cpp, 2),
        "base_cpp": round(base_cpp, 2),
        "bonus_pct": bonus_pct,
        "bonus_end": (bonus or {}).get("end_date") or "",
        "basis": program["basis"],
        "url": program["url"],
        "cash_url": cash_url or "",
        "checked_at": checked_at,
    }


def make_hotel_award(program_key, hotel, bonus, now):
    program = AWARD_HOTELS.get(program_key)
    if not program:
        return None
    points_per_night = award_hotel_points(program, hotel.get("hotel") or "")
    if not points_per_night:
        return None
    cash_per_night = float(hotel.get("price_per_night") or 0)
    nights = int(hotel.get("nights") or 0)
    if cash_per_night <= 0 or nights <= 0:
        return None
    cash_total = float(hotel.get("price_total") or cash_per_night * nights)
    points_total = points_per_night * nights
    base_cpp = cash_per_night / points_per_night * 100.0
    bonus_pct = int((bonus or {}).get("bonus_pct") or 0)
    cpp = base_cpp * (1.0 + bonus_pct / 100.0)
    if round(cpp, 2) <= CHASE_PORTAL_CPP:
        return None
    return {
        "key": f"hotel|{program_key}|{hotel.get('key') or hotel.get('hotel')}|{hotel.get('checkin')}|{hotel.get('checkout')}",
        "kind": "hotel",
        "program": program_key,
        "program_name": program["title"],
        "hotel": hotel.get("hotel") or "Отель",
        "city": hotel.get("city") or "",
        "country": hotel.get("country") or "",
        "region": hotel.get("region") or "",
        "checkin": hotel.get("checkin") or "",
        "checkout": hotel.get("checkout") or "",
        "nights": nights,
        "guests": hotel.get("guests") or HOTEL_GUESTS,
        "cash_usd": round(cash_total, 2),
        "cash_per_night": round(cash_per_night, 2),
        "points": int(points_total),
        "points_per_night": int(points_per_night),
        "portal_points": portal_points(cash_total),
        "cpp": round(cpp, 2),
        "base_cpp": round(base_cpp, 2),
        "bonus_pct": bonus_pct,
        "bonus_end": (bonus or {}).get("end_date") or "",
        "basis": program["basis"],
        "url": program["url"],
        "cash_url": hotel.get("url") or "",
        "checked_at": now.isoformat(),
    }


def scan_awards(now, local_now, deals, hotels):
    bonuses, bonus_status = fetch_chase_transfer_bonuses(local_now.date())
    bonus_map = {item["program"]: item for item in bonuses}
    options = []

    for row in fetch_award_cash_routes(local_now):
        for program_key in AWARD_AIRLINES:
            option = make_flight_award(
                program_key,
                row["cash_usd"],
                row["origin"],
                row["destination"],
                row["destination_city"],
                row["destination_country"],
                row["region"],
                row["depart_date"],
                row["return_date"],
                row["cabin"],
                row["nights"],
                row.get("airline") or "",
                row.get("booking_url") or "",
                bonus_map.get(program_key),
                now.isoformat(),
            )
            if option:
                options.append(option)

    for deal in deals or []:
        region = deal.get("region")
        if region not in ALLOWED_REGIONS:
            continue
        for program_key in AWARD_AIRLINES:
            option = make_flight_award(
                program_key,
                deal.get("price_usd") or 0,
                deal.get("origin") or "",
                deal.get("destination") or "",
                deal.get("destination_city") or "",
                deal.get("destination_country") or "",
                region,
                deal.get("depart_date") or "",
                deal.get("return_date") or "",
                "economy",
                int(deal.get("nights") or 0),
                deal.get("airline") or "",
                deal.get("booking_url") or deal.get("url") or "",
                bonus_map.get(program_key),
                now.isoformat(),
            )
            if option:
                options.append(option)

    for hotel in hotels or []:
        name = hotel.get("hotel") or ""
        for program_key, program in AWARD_HOTELS.items():
            if not award_hotel_points(program, name):
                continue
            option = make_hotel_award(program_key, hotel, bonus_map.get(program_key), now)
            if option:
                options.append(option)
            break

    merged = {}
    for option in options:
        merged.setdefault(option["key"], option)
    result = sorted(
        merged.values(),
        key=lambda item: (
            0 if item.get("bonus_pct") else 1,
            -float(item.get("cpp") or 0),
            int(item.get("points") or 0),
        ),
    )[:MAX_AWARD_OPTIONS]

    sources = [
        {
            "name": "Chase Ultimate Rewards",
            "status": "ok",
            "found": len(result),
            "note": f"{len(result)} выгоднее 1.25¢" if result else "ничего не выгоднее 1.25¢",
        },
        bonus_status,
    ]
    return result, bonuses, sources


def calendar_key(origin, destination):
    return f"{(origin or '').upper()}|{(destination or '').upper()}"


def scan_calendars(now, local_now, deals, state):
    existing = state.get("calendars") if isinstance(state.get("calendars"), dict) else {}
    calendars = dict(existing)
    routes = {}
    for deal in deals or []:
        origin = (deal.get("origin") or "").upper()
        destination = (deal.get("destination") or "").upper()
        if origin not in ORIGIN_CITIES or not destination:
            continue
        key = calendar_key(origin, destination)
        if key in routes:
            continue
        routes[key] = {
            "origin": origin,
            "destination": destination,
            "city": deal.get("destination_city") or destination,
            "country": deal.get("destination_country") or "",
            "region": deal.get("region") or "us",
        }
    for old_cal in calendars.values():
        if not isinstance(old_cal, dict) or len(routes) >= MAX_CALENDARS:
            continue
        origin = (old_cal.get("origin") or "").upper()
        destination = (old_cal.get("destination") or "").upper()
        if origin not in ORIGIN_CITIES or not destination:
            continue
        key = calendar_key(origin, destination)
        if key in routes:
            continue
        routes[key] = {
            "origin": origin,
            "destination": destination,
            "city": old_cal.get("destination_city") or destination,
            "country": old_cal.get("destination_country") or "",
            "region": old_cal.get("region") or "us",
        }
    if not routes:
        return calendars

    today = local_now.date()
    deadline = time.time() + CALENDAR_TIME_BUDGET
    failures = 0
    stop = False
    session = None
    try:
        session = gf_browser_session()
        if session is not None:
            try:
                session.ensure()
            except Exception as exc:
                print(f"[warn] Chrome для графика цен: {exc}", flush=True)
                session = None
    except Exception as exc:
        print(f"[warn] Chrome для графика цен: {exc}", flush=True)
        session = None

    try:
        for key, meta in list(routes.items())[:MAX_CALENDARS]:
            if stop or time.time() > deadline:
                break
            old = calendars.get(key) if isinstance(calendars.get(key), dict) else {}
            old_days = {}
            for day in old.get("days") or []:
                if isinstance(day, dict) and day.get("depart"):
                    old_days[day["depart"]] = day

            deal_by_date = {}
            for deal in deals or []:
                if (deal.get("origin") or "").upper() != meta["origin"]:
                    continue
                if (deal.get("destination") or "").upper() != meta["destination"]:
                    continue
                if deal.get("depart_date"):
                    deal_by_date[deal["depart_date"]] = deal

            graph = None
            if session is not None and time.time() <= deadline:
                try:
                    graph = calendar_graph_prices(
                        session,
                        meta["origin"],
                        meta["destination"],
                        today,
                        today + timedelta(days=CALENDAR_NIGHTS),
                    )
                    print(f"[info] график цен {key}: {len(graph)} дат", flush=True)
                except Exception as exc:
                    print(f"[warn] график цен {key}: {exc}", flush=True)
                    graph = None
            use_live_pages = not graph

            day_map = {}
            fail_reasons = {}
            live_results = {}
            offsets = list(range(CALENDAR_DAYS))
            offsets.sort(
                key=lambda off: (
                    old_days.get((today + timedelta(days=off)).isoformat(), {}) or {}
                ).get("checked_at")
                or ""
            )
            if use_live_pages:
                pending = list(offsets)
                passes = 0
                while pending and passes < 4 and not stop and time.time() <= deadline:
                    if passes:
                        time.sleep(min(15, 5 * passes))
                    next_pending = []
                    streak = 0
                    for offset in pending:
                        if stop or time.time() > deadline:
                            next_pending.append(offset)
                            continue
                        dep = today + timedelta(days=offset)
                        ret = dep + timedelta(days=CALENDAR_NIGHTS)
                        dep_s = dep.isoformat()
                        live = None
                        try:
                            live = google_live_search(
                                meta["origin"],
                                meta["destination"],
                                dep,
                                ret,
                                CALENDAR_MAX_PRICE,
                                seat="economy",
                            )
                            failures = 0
                        except Exception as exc:
                            failures += 1
                            print(
                                f"[warn] календарь {meta['origin']}-{meta['destination']} {dep_s}: {exc}",
                                flush=True,
                            )
                            if failures >= 4:
                                stop = True
                        if live and live.get("price"):
                            live_results[dep_s] = live
                            streak = 0
                            time.sleep(0.7)
                        else:
                            reason_key = GF_FAIL_REASON or "none"
                            fail_reasons[reason_key] = fail_reasons.get(reason_key, 0) + 1
                            next_pending.append(offset)
                            streak += 1
                            time.sleep(0.4 if streak < 5 else min(3.0, 0.4 * streak))
                    pending = next_pending
                    passes += 1

            for offset in offsets:
                dep = today + timedelta(days=offset)
                ret = dep + timedelta(days=CALENDAR_NIGHTS)
                dep_s = dep.isoformat()
                ret_s = ret.isoformat()
                old_day = old_days.get(dep_s)
                deal = deal_by_date.get(dep_s)
                graph_price = None
                if graph:
                    value = graph.get(dep_s)
                    if isinstance(value, (int, float)) and value > 0:
                        graph_price = float(value)
                live = live_results.get(dep_s)
                bad, reason = inconvenience(dep, ret, local_now)
                weekend = dep.weekday() >= 4
                if graph_price:
                    fallback = old_day if isinstance(old_day, dict) else {}
                    if not fallback and deal:
                        fallback = {
                            "airline": deal.get("airline") or "",
                            "stops": deal.get("stops"),
                            "direct": deal.get("direct"),
                            "booking_url": deal.get("booking_url") or deal.get("url") or "",
                        }
                    entry = {
                        "depart": dep_s,
                        "return": ret_s,
                        "price_usd": round(graph_price, 2),
                        "airline": fallback.get("airline") or "",
                        "stops": fallback.get("stops"),
                        "direct": fallback.get("direct"),
                        "booking_url": fallback.get("booking_url") or "",
                        "checked_at": now.isoformat(),
                        "inconvenient": bad,
                        "inconvenient_reason": reason,
                        "weekend": weekend,
                    }
                elif live and live.get("price"):
                    entry = {
                        "depart": dep_s,
                        "return": ret_s,
                        "price_usd": round(float(live["price"]), 2),
                        "airline": ", ".join((live.get("airlines") or [])[:3]),
                        "stops": live.get("stops"),
                        "direct": bool(live.get("direct")),
                        "booking_url": live.get("booking_url") or "",
                        "checked_at": now.isoformat(),
                        "inconvenient": bad,
                        "inconvenient_reason": reason,
                        "weekend": weekend,
                    }
                elif isinstance(old_day, dict) and old_day.get("price_usd"):
                    entry = dict(old_day)
                    entry["return"] = ret_s
                    entry["inconvenient"] = bad
                    entry["inconvenient_reason"] = reason
                    entry["weekend"] = weekend
                elif deal:
                    entry = {
                        "depart": dep_s,
                        "return": ret_s,
                        "price_usd": round(float(deal.get("price_usd") or 0), 2) or None,
                        "airline": deal.get("airline") or "",
                        "stops": deal.get("stops"),
                        "direct": deal.get("direct"),
                        "booking_url": deal.get("booking_url") or deal.get("url") or "",
                        "checked_at": deal.get("price_checked_at") or now.isoformat(),
                        "inconvenient": bad,
                        "inconvenient_reason": reason,
                        "weekend": weekend,
                    }
                else:
                    entry = {
                        "depart": dep_s,
                        "return": ret_s,
                        "price_usd": None,
                        "airline": "",
                        "stops": None,
                        "direct": None,
                        "booking_url": "",
                        "checked_at": None,
                        "inconvenient": bad,
                        "inconvenient_reason": reason,
                        "weekend": weekend,
                    }
                day_map[dep_s] = entry

            days = [day_map[(today + timedelta(days=offset)).isoformat()] for offset in range(CALENDAR_DAYS)]
            # Для самых дешёвых дней, известных только по графику, уточняем
            # авиакомпанию и ссылку на бронирование на странице поиска.
            if graph:
                enrich = sorted(
                    [
                        day
                        for day in days
                        if day.get("price_usd") and not day.get("airline") and not day.get("booking_url")
                    ],
                    key=lambda day: float(day.get("price_usd") or 0),
                )[:3]
                for day in enrich:
                    if time.time() > deadline:
                        break
                    try:
                        dep_d = date.fromisoformat(day["depart"])
                        ret_d = date.fromisoformat(day["return"])
                        live = google_live_search(
                            meta["origin"],
                            meta["destination"],
                            dep_d,
                            ret_d,
                            CALENDAR_MAX_PRICE,
                            seat="economy",
                        )
                    except Exception:
                        live = None
                    if live and live.get("price"):
                        day["airline"] = ", ".join((live.get("airlines") or [])[:3])
                        day["stops"] = live.get("stops")
                        day["direct"] = bool(live.get("direct"))
                        day["booking_url"] = live.get("booking_url") or ""
                        day["checked_at"] = now.isoformat()
            filled = sum(1 for day in days if day.get("price_usd"))
            calendars[key] = {
                "key": key,
                "origin": meta["origin"],
                "destination": meta["destination"],
                "destination_city": meta["city"],
                "destination_country": meta["country"],
                "region": meta["region"],
                "nights": CALENDAR_NIGHTS,
                "updated_at": now.isoformat(),
                "partial": filled < CALENDAR_DAYS,
                "days": days,
            }
            print(f"[info] календарь {key}: {filled}/{len(days)} дат", flush=True)
            if fail_reasons:
                print(f"[debug] календарь {key} причины: {fail_reasons}", flush=True)
                if GF_FAIL_SAMPLE:
                    print(f"[debug] календарь {key} пример: {GF_FAIL_SAMPLE}", flush=True)
            priced_dates = [day["depart"][5:] for day in days if day.get("price_usd")]
            print(f"[debug] календарь {key} даты: {','.join(priced_dates)}", flush=True)
    finally:
        close_gf_browser()

    if len(calendars) > MAX_CALENDARS:
        ordered = sorted(
            calendars.items(),
            key=lambda item: str((item[1] or {}).get("updated_at") or ""),
            reverse=True,
        )
        calendars = dict(ordered[:MAX_CALENDARS])
    return calendars


# --------------------------------------------------------------------------
# Отчёт и доставка
# --------------------------------------------------------------------------


def money(value):
    if value is None:
        return "—"
    if abs(value - round(value)) < 0.005:
        return f"${value:,.0f}"
    return f"${value:,.2f}"


def fmt_date(value):
    try:
        d = date.fromisoformat(str(value)[:10])
        return d.strftime("%d.%m.%Y")
    except Exception:
        return str(value)


def fmt_local(iso_value):
    dt = parse_dt(iso_value)
    if not dt:
        return ""
    return dt.astimezone(TZ).strftime("%d.%m %H:%M")


def describe_deal(deal, index):
    origin = deal.get("origin") or ""
    destination = deal.get("destination") or ""
    city = deal.get("destination_city") or destination
    country = deal.get("destination_country") or ""
    where = f"{city}, {country}" if country and country not in city else city
    price = money(deal.get("price_usd"))
    flags = []
    if deal.get("mistake"):
        flags.append("MISTAKE / ERROR FARE")
    if deal.get("inconvenient_dates"):
        flags.append("неудобные даты")
    suffix = f" · {' · '.join(flags)}" if flags else ""
    lines = [f"{index}. {origin} → {destination} · {where} — {price}{suffix}"]
    stops = deal.get("stops")
    if stops == 0:
        stops_txt = "прямой"
    elif stops is None:
        stops_txt = "пересадки уточнить"
    else:
        stops_txt = f"с пересадкой ({stops})"
    lines.append(
        f"   {deal.get('airline') or 'Авиакомпания не указана'} · {stops_txt} · "
        f"{fmt_date(deal.get('depart_date'))} – {fmt_date(deal.get('return_date'))} "
        f"({deal.get('nights')} ноч.)"
    )
    lines.append(f"   Откуда: {origin} ({deal.get('origin_city') or ''}) · туда-обратно, за человека")
    if deal.get("inconvenient_dates") and deal.get("inconvenient_reason"):
        lines.append(f"   ⚠ {deal['inconvenient_reason']}")
    sources = deal.get("sources") or []
    if len(sources) > 1:
        lines.append("   Источники: " + ", ".join(sources))
    lines.append(f"   Цена проверена: {deal.get('price_source')} · {fmt_local(deal.get('price_checked_at'))} (NY)")
    lines.append(f"   Бронь/проверка: {deal.get('booking_url')}")
    if deal.get("url") and deal.get("url") != deal.get("booking_url"):
        lines.append(f"   Источник: {deal.get('url')}")
    return "\n".join(lines)


def describe_hotel(deal, index):
    hotel = deal.get("hotel") or "Отель"
    city = deal.get("city") or ""
    country = deal.get("country") or ""
    where = f"{city}, {country}" if country and country not in city else city
    price = money(deal.get("price_per_night"))
    total = money(deal.get("price_total"))
    usual = money(deal.get("usual_price_per_night"))
    usual_total = money(deal.get("usual_price_total"))
    nights = deal.get("nights") or 0
    nights_txt = f"{nights} {plural_ru(nights, 'ночь', 'ночи', 'ночей')}"
    lines = [
        f"{index}. {hotel} — {where}",
        f"   {price}/ночь · {total} за {nights_txt} · {deal.get('guests') or 2} взрослых · "
        f"скидка {deal.get('discount_pct')}% ({deal.get('label') or 'DEAL'})",
        f"   Обычная цена: {usual}/ночь · {usual_total} за {nights_txt} ({deal.get('usual_basis') or 'обычная цена'})",
        f"   {fmt_date(deal.get('checkin'))} – {fmt_date(deal.get('checkout'))} · {nights_txt}",
    ]
    sources = deal.get("sources") or []
    if len(sources) > 1:
        lines.append("   Источники: " + ", ".join(sources))
    lines.append(
        f"   Цена проверена: {deal.get('price_source')} · {fmt_local(deal.get('price_checked_at'))} (NY)"
    )
    lines.append(f"   Бронь/проверка: {deal.get('url')}")
    return "\n".join(lines)


def plural_ru(n, one, few, many):
    n = abs(int(n or 0))
    if n % 10 == 1 and n % 100 != 11:
        return one
    if 2 <= n % 10 <= 4 and not (10 <= n % 100 <= 20):
        return few
    return many


def build_report(notify_deals, notify_hotels, local_now, hotel_total=None):
    parts = [
        f"Мониторинг путешествий · {local_now.strftime('%d.%m %H:%M')} America/New_York",
        "MCO / MIA · перелёты и отели",
    ]
    mistakes = [d for d in (notify_deals or []) if d.get("mistake")]
    regular = [d for d in (notify_deals or []) if not d.get("mistake")]
    if mistakes:
        parts.extend(["", "MISTAKE / ERROR FARES"])
        for i, deal in enumerate(mistakes, 1):
            parts.append(describe_deal(deal, i))
    if regular:
        parts.extend(["", "ПЕРЕЛЁТЫ ПО ПОРОГАМ"])
        for i, deal in enumerate(regular, 1):
            parts.append(describe_deal(deal, i))
    if notify_hotels:
        parts.extend(["", "ОТЕЛИ (реальная скидка от обычной цены)"])
        for i, deal in enumerate(notify_hotels, 1):
            parts.append(describe_hotel(deal, i))
        if hotel_total and hotel_total > len(notify_hotels):
            parts.append(f"   В спейсе ещё {hotel_total - len(notify_hotels)} отелей с сильными ценами.")
    parts.extend(["", "Ничего не бронируется и не оплачивается автоматически."])
    return "\n".join(parts)


def write_report(report):
    os.makedirs(REPORT_DIR, exist_ok=True)
    with open(REPORT_PATH, "w", encoding="utf-8") as fh:
        fh.write(report + "\n")


def telegram_chat_id(token, state):
    chat = (os.environ.get("TELEGRAM_CHAT_ID") or "").strip()
    if chat:
        return chat
    cached = str(state.get("telegram_chat_id") or "").strip()
    if cached:
        return cached
    try:
        data = json.loads(http_get(f"https://api.telegram.org/bot{token}/getUpdates?timeout=0", retries=0) or "{}")
        for update in reversed(data.get("result") or []):
            message = update.get("message") or update.get("channel_post") or {}
            chat_obj = message.get("chat") or {}
            if chat_obj.get("id"):
                found = str(chat_obj["id"])
                state["telegram_chat_id"] = found
                return found
    except Exception as exc:
        print(f"[warn] telegram getUpdates: {exc}", flush=True)
    # Общий chat_id уже мог быть найден старым монитором в state/state.json.
    try:
        with open(os.path.join(BASE_DIR, "state", "state.json"), "r", encoding="utf-8") as fh:
            old = json.load(fh)
        found = str(old.get("telegram_chat_id") or "").strip()
        if found:
            state["telegram_chat_id"] = found
            return found
    except Exception:
        pass
    return ""


def send_telegram(text, state):
    token = os.environ.get("TELEGRAM_BOT_TOKEN")
    if not token:
        return False
    chat = telegram_chat_id(token, state)
    if not chat:
        print("[warn] telegram: нет chat_id", flush=True)
        return False
    chunks = [text[i : i + 3900] for i in range(0, len(text), 3900)]
    try:
        for chunk in chunks:
            payload = json.dumps(
                {"chat_id": chat, "text": chunk, "disable_web_page_preview": True}
            ).encode("utf-8")
            req = urllib.request.Request(
                f"https://api.telegram.org/bot{token}/sendMessage",
                data=payload,
                headers={"User-Agent": UA, "Content-Type": "application/json", "Accept": "application/json"},
            )
            with urllib.request.urlopen(req, timeout=40) as resp:
                resp.read()
        return True
    except Exception as exc:
        print(f"[warn] telegram: {exc}", flush=True)
        return False


def create_github_issue(report, local_now):
    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
    repo = os.environ.get("GITHUB_REPOSITORY")
    if not token or not repo:
        return False
    if os.environ.get("TRAVEL_REPORT_ISSUE", "1") != "1":
        return False
    try:
        payload = json.dumps(
            {
                "title": f"Перелёты {local_now.strftime('%d.%m %H:%M')} (MCO / MIA)",
                "body": report,
            }
        ).encode("utf-8")
        req = urllib.request.Request(
            f"https://api.github.com/repos/{repo}/issues",
            data=payload,
            headers={
                "User-Agent": UA,
                "Authorization": f"Bearer {token}",
                "X-GitHub-Api-Version": "2022-11-28",
                "Content-Type": "application/json",
                "Accept": "application/vnd.github+json",
            },
        )
        with urllib.request.urlopen(req, timeout=40) as resp:
            resp.read()
        return True
    except Exception as exc:
        print(f"[warn] issue: {exc}", flush=True)
        return False


# --------------------------------------------------------------------------
# Состояние и главный сценарий
# --------------------------------------------------------------------------


def load_state():
    default = {
        "seen": {},
        "last_run": None,
        "last_auto_run": None,
        "telegram_chat_id": "",
        "deals": [],
        "sources": [],
        "hotels": [],
        "hotel_sources": [],
        "awards": [],
        "award_bonuses": [],
        "award_sources": [],
        "price_history": {},
        "calendars": {},
        "hotel_seen": {},
        "hotel_history": {},
        "hotel_ts_cache": {},
        "thresholds": dict(DEFAULT_THRESHOLDS),
        "report_updated_at": None,
        "last_notified_at": None,
    }
    try:
        with open(STATE_PATH, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        if isinstance(data, dict):
            for key, value in default.items():
                data.setdefault(key, value)
            data.setdefault("seen", {})
            return data
    except Exception:
        pass
    return default


def record_price_history(history, key, price, now):
    if not key or price is None:
        return
    try:
        value = round(float(price), 2)
    except Exception:
        return
    item = history.get(key)
    if not isinstance(item, dict) or not isinstance(item.get("entries"), list):
        item = {"entries": []}
    entries = item["entries"]
    today = now.astimezone(TZ).date().isoformat()
    last = entries[-1] if entries else None
    same_price = False
    last_day = ""
    if isinstance(last, dict):
        try:
            same_price = abs(float(last.get("price")) - value) < 0.005
        except Exception:
            same_price = False
        last_dt = parse_dt(last.get("at") or "")
        if last_dt:
            last_day = last_dt.astimezone(TZ).date().isoformat()
    if same_price and last_day == today:
        return
    entries.append({"at": now.isoformat(), "price": value})
    if len(entries) > MAX_PRICE_HISTORY_ENTRIES:
        del entries[:-MAX_PRICE_HISTORY_ENTRIES]
    history[key] = {"entries": entries, "updated": now.isoformat()}


def update_price_history(history, deals, hotels, awards, now):
    if not isinstance(history, dict):
        history = {}
    for deal in deals or []:
        key = f"flight|{deal.get('origin')}|{deal.get('destination')}|{deal.get('depart_date')}|{deal.get('return_date')}"
        record_price_history(history, key, deal.get("price_usd"), now)
    for hotel in hotels or []:
        key = f"hotel|{hotel.get('key')}"
        record_price_history(history, key, hotel.get("price_per_night"), now)
    for award in awards or []:
        key = f"award|{award.get('key')}"
        record_price_history(history, key, award.get("points"), now)
    if len(history) > MAX_PRICE_HISTORY_KEYS:
        ordered = sorted(
            history.items(),
            key=lambda item: str((item[1] or {}).get("updated") or ""),
            reverse=True,
        )
        history = dict(ordered[:MAX_PRICE_HISTORY_KEYS])
    return history


def save_state(state):
    os.makedirs(os.path.dirname(STATE_PATH), exist_ok=True)
    tmp = STATE_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(state, fh, ensure_ascii=False, indent=1, sort_keys=True)
    os.replace(tmp, STATE_PATH)


def time_to_run(local_now, state):
    if os.environ.get("FORCE_RUN") == "1":
        return True
    # Два cron-слота (13:00 и 14:00 UTC) покрывают летнее и зимнее время.
    if local_now.hour not in (9, 10):
        return False
    # Ручной запуск вчера вечером не должен отменять плановый скан утром:
    # защита от второго слота смотрим только по автоматическим запускам.
    last_auto = parse_dt(state.get("last_auto_run") or "")
    if last_auto and last_auto.astimezone(TZ).date() == local_now.date():
        return False
    return True


def main():
    now = datetime.now(timezone.utc)
    local_now = now.astimezone(TZ)
    state = load_state()

    if not time_to_run(local_now, state):
        print(f"[info] не окно запуска ({local_now.strftime('%H:%M %Z')}) — пропуск", flush=True)
        write_summary(f"Не окно запуска ({local_now.strftime('%H:%M %Z')}) — пропуск.")
        return 0

    source_status = init_source_status()
    raw = collect_raw(now, source_status)
    deals = []
    for row in raw:
        try:
            deal = evaluate_item(row, now, local_now, source_status)
        except Exception as exc:
            print(f"[warn] ошибка разбора {row.get('link')}: {exc}", flush=True)
            deal = None
        if deal:
            deals.append(deal)

    try:
        google_deals, google_status = fetch_google_flights_explore(now, local_now)
    except Exception as exc:
        print(f"[warn] Google Flights Explore упал: {exc}", flush=True)
        google_deals = []
        google_status = {
            "name": "Google Flights Explore",
            "status": "error",
            "found": 0,
            "note": "ошибка живого поиска",
        }
    source_status["Google Flights Explore"] = google_status
    deals.extend(google_deals)
    deals = dedupe_deals(deals)

    try:
        hotels, hotel_status_map = scan_hotels(now, local_now, state)
    except Exception as exc:
        print(f"[warn] скан отелей упал: {exc}", flush=True)
        hotels = []
        hotel_status_map = init_hotel_source_status()
        for name in HOTEL_SOURCE_NAMES:
            hotel_status_map[name] = {
                "name": name,
                "status": "error",
                "found": 0,
                "note": "ошибка скана отелей",
            }
    hotel_sources = [hotel_status_map[name] for name in HOTEL_SOURCE_NAMES]

    try:
        awards, award_bonuses, award_sources = scan_awards(now, local_now, deals, hotels)
        print(
            f"[info] award-вариантов выгоднее {CHASE_PORTAL_CPP}¢: {len(awards)}, "
            f"активных бонусов Chase: {len(award_bonuses)}",
            flush=True,
        )
    except Exception as exc:
        print(f"[warn] скан award-вариантов упал: {exc}", flush=True)
        awards = []
        award_bonuses = []
        award_sources = [
            {"name": "Chase Ultimate Rewards", "status": "error", "found": 0, "note": "ошибка скана"},
            {"name": "Frequent Miler", "status": "error", "found": 0, "note": "ошибка скана"},
        ]

    try:
        calendars = scan_calendars(now, local_now, deals, state)
        print(f"[info] календарей цен в состоянии: {len(calendars)}", flush=True)
    except Exception as exc:
        print(f"[warn] скан календаря цен упал: {exc}", flush=True)
        calendars = state.get("calendars") if isinstance(state.get("calendars"), dict) else {}

    # Отчёт: только то, что проходит порог (mistake — вне порогов) и ещё не отправлялось
    # либо подешевело больше чем на 5%.
    seen = state.setdefault("seen", {})
    notify_deals = []
    for deal in deals:
        threshold_pass = deal.get("mistake") or (deal.get("price_usd") or 1e9) <= DEFAULT_THRESHOLDS.get(
            deal.get("region"), 0
        )
        if not threshold_pass:
            continue
        key = f"{deal['origin']}-{deal['destination']}-{deal['depart_date']}-{deal['return_date']}"
        old = seen.get(key)
        if old:
            old_price = old.get("price")
            unchanged = old_price is not None and deal["price_usd"] >= float(old_price) * PRICE_DROP_REPEAT
            if unchanged and old.get("notified"):
                continue
        notify_deals.append(deal)

    hotel_seen = state.setdefault("hotel_seen", {})
    notify_hotels = []
    for hotel in hotels:
        key = hotel.get("key") or hotel_history_key(
            hotel.get("city") or "",
            hotel.get("hotel") or "",
            date.fromisoformat(hotel.get("checkin") or date.today().isoformat()),
            date.fromisoformat(hotel.get("checkout") or date.today().isoformat()),
        )
        hotel["key"] = key
        old = hotel_seen.get(key)
        if old:
            old_price = old.get("price")
            if old_price is not None and hotel["price_per_night"] >= float(old_price) * PRICE_DROP_REPEAT:
                continue
        notify_hotels.append(hotel)

    state["last_run"] = now.isoformat()
    if os.environ.get("FORCE_RUN") != "1":
        state["last_auto_run"] = now.isoformat()
    state["deals"] = deals
    state["sources"] = [source_status[name] for name in SOURCE_NAMES]
    state["hotels"] = hotels
    state["hotel_sources"] = hotel_sources
    state["awards"] = awards
    state["award_bonuses"] = award_bonuses
    state["award_sources"] = award_sources
    state["price_history"] = update_price_history(state.get("price_history"), deals, hotels, awards, now)
    state["calendars"] = calendars
    state["thresholds"] = dict(DEFAULT_THRESHOLDS)
    state["report_updated_at"] = now.isoformat()
    state["manual_run"] = os.environ.get("FORCE_RUN") == "1"

    report_hotels = notify_hotels[:MAX_REPORT_HOTELS]
    delivered = False
    notified_deal_keys = {
        f"{deal['origin']}-{deal['destination']}-{deal['depart_date']}-{deal['return_date']}"
        for deal in notify_deals
    }
    if notify_deals or report_hotels:
        report = build_report(notify_deals, report_hotels, local_now, hotel_total=len(hotels))
        write_report(report)
        delivered = send_telegram(report, state)
        write_summary(
            "Доставка: " + ("Telegram" if delivered else "issue в GitHub (Telegram не сработал или не настроен)")
        )
        if not delivered:
            create_github_issue(report, local_now)
        state["last_notified_at"] = now.isoformat()
        write_summary("\n---\n\n" + report)
        print(report, flush=True)
    else:
        print("[info] ничего нового не прошло фильтр; в чат не пишем", flush=True)
        write_summary("В чат не пишем: нет новых предложений, прошедших фильтр.")

    # Все увиденные предложения считаем просмотренными: сохранённые в спейсе
    # не придут в отчёт повторно, пока цена не упадёт больше чем на 5%.
    for deal in deals:
        key = f"{deal['origin']}-{deal['destination']}-{deal['depart_date']}-{deal['return_date']}"
        old = seen.get(key) or {}
        old_price = old.get("price")
        price = float(deal.get("price_usd") or 0)
        if old_price is not None:
            price = min(price, float(old_price))
        fired = key in notified_deal_keys
        seen[key] = {
            "first": old.get("first") or now.isoformat(),
            "notified": now.isoformat() if fired else (old.get("notified") or ""),
            "price": price,
            "title": f"{deal.get('origin')}-{deal.get('destination')} {deal.get('depart_date')}",
        }
    # В отчёт попадают только лучшие 10 отелей, но остальные тоже считаем
    # просмотренными, чтобы не присылать их пачкой на следующий день.
    for hotel in hotels:
        key = hotel["key"]
        old = hotel_seen.get(key) or {}
        old_price = old.get("price")
        price = float(hotel.get("price_per_night") or 0)
        if old_price is not None:
            price = min(price, float(old_price))
        hotel_seen[key] = {
            "first": old.get("first") or now.isoformat(),
            "notified": old.get("notified") or now.isoformat(),
            "price": price,
            "title": f"{hotel.get('hotel')} {hotel.get('city')} {hotel.get('checkin')}",
        }

    # чистим старые записи seen
    for key in list(seen.keys()):
        first = parse_dt(seen[key].get("first") or "")
        if first and (now - first).days > SEEN_TTL_DAYS * 3:
            seen.pop(key, None)
    for key in list(hotel_seen.keys()):
        first = parse_dt(hotel_seen[key].get("first") or "")
        if first and (now - first).days > SEEN_TTL_DAYS * 3:
            hotel_seen.pop(key, None)

    save_state(state)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
