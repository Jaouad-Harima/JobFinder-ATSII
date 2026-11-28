
from flask import Flask, render_template, request, jsonify
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone, timedelta
from email.utils import parsedate_to_datetime
from urllib.parse import quote_plus
from threading import Lock
import feedparser
import requests
import re
import html
import unicodedata
import time

app = Flask(__name__)

# ==========================================
# CONFIGURATION
# ==========================================

HOURS_LIMIT = 48
PER_PAGE = 10
MAX_RESULTS = 1000
TIMEOUT = 12
MAX_WORKERS = 16
CACHE_SECONDS = 180

MAX_EMAIL_CHECKS = 80
EMAIL_WORKERS = 8
EMAIL_TIMEOUT = 8

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 Chrome/124.0 Safari/537.36"
    )
}

cache = {}
cache_lock = Lock()
source_status = {}
status_lock = Lock()

# ==========================================
# DOMAIN KEYWORDS
# ==========================================

KEYWORDS = {
    "automatisme": [
        "automatisme", "automaticien", "automatique",
        "automatisation", "automate", "automates",
        "siemens", "s7-1200", "s7-1500", "s7-400",
        "tia portal", "wincc", "step 7", "plc",
        "scada", "hmi", "rockwell", "allen bradley",
        "schneider", "control command", "commande",
        "instrumentation", "regulation", "régulation",
        "variateur", "supervision", "systèmes automatisés",
        "automation", "commissioning", "robotique",
        "contrôle commande", "controle commande",
        "électro-automatisme", "electro-automatisme"
    ],

    "electrique": [
        "électricité", "electricite", "électrique",
        "electrique", "électrotechnique", "electrotechnique",
        "électricien", "electricien", "électromécanique",
        "electromecanique", "génie électrique",
        "genie electrique", "courant fort",
        "courant faible", "photovoltaïque",
        "photovoltaique", "câblage électrique",
        "cablage electrique", "haute tension",
        "basse tension", "installation électrique",
        "installation electrique"
    ],

    "maintenance": [
        "maintenance", "maintenancier", "technicien maintenance",
        "maintenance industrielle", "électromécanicien",
        "electromecanicien", "mécanique industrielle",
        "mecanique industrielle", "instrumentation",
        "hydraulique", "pneumatique", "gmao",
        "fiabilité", "fiabilite", "préventive",
        "preventive", "corrective", "technicien process",
        "superviseur maintenance", "entretien industriel"
    ],

    "automobile": [
        "automobile", "automotive", "mécatronique",
        "mecatronique", "câblage automobile",
        "cablage automobile", "faisceaux",
        "wire harness", "injection plastique",
        "assemblage automobile", "production automobile",
        "renault", "stellantis", "yazaki",
        "lear", "aptiv", "sews", "forvia",
        "technicien automobile", "industrie automobile"
    ]
}

# ==========================================
# AUTOMATISME SEARCH TERMS
# ==========================================

AUTOMATISME_EXTRA_TERMS = [
    '"ingénieur systèmes automatisés" Maroc',
    '"technicien systèmes automatisés" Maroc',
    '"technicien automatisme industriel" Casablanca',
    '"automaticien industriel" Rabat',
    '"automaticien industriel" Tanger',
    '"automaticien industriel" Kénitra',
    '"automaticien industriel" Safi',
    '"automaticien industriel" Jorf Lasfar',
    '"ingénieur automatisme" Casablanca',
    '"ingénieur automatisme" Tanger',
    '"ingénieur automatisme" Kénitra',
    '"technicien contrôle commande" Maroc',
    '"technicien instrumentation régulation" Maroc',
    '"technicien maintenance automatisme" Maroc',
    '"ingénieur systèmes de contrôle" Maroc',
    '"technicien systèmes de contrôle" Maroc',
    '"programmation automate Siemens" Maroc',
    '"programmation automate Schneider" Maroc',
    '"Siemens S7-1200" Maroc emploi',
    '"Siemens S7-1500" Maroc emploi',
    '"Siemens S7-400" Maroc emploi',
    '"TIA Portal" recrutement Maroc',
    '"WinCC" recrutement Maroc',
    '"Step 7" automaticien Maroc',
    '"Allen Bradley" Maroc technicien',
    '"Rockwell Automation" Maroc emploi',
    '"HMI" automatisme Maroc recrutement',
    '"variateur de vitesse" technicien Maroc',
    '"régulation industrielle" Maroc emploi',
    '"automatisme et instrumentation" Maroc',
    '"électricité automatisme" Maroc recrutement',
    '"technicien électro-automatisme" Maroc',
    '"ingénieur automatisation industrielle" Maroc',
    '"chargé automatisme" Maroc',
    '"technicien bureau études automatisme" Maroc',
    '"technicien mise en service industriel" Maroc',
    '"commissioning automation" Morocco',
    '"industrial automation engineer" Morocco',
    '"PLC programmer" Morocco jobs',
    '"control systems engineer" Morocco',
    '"automation technician" Morocco jobs',
    'OCP automaticien recrutement Maroc',
    'OCP ingénieur automatisme Maroc',
    'JESA automatisme recrutement Maroc',
    'Lear Corporation automaticien Maroc',
    'Yazaki automatisme Maroc recrutement',
    'SEWS automaticien Maroc',
    'Aptiv automatisme Maroc emploi',
    'Stellantis automaticien Maroc',
    'Renault Tanger automatisme recrutement',
    'Safran automatisme Maroc emploi',
    'Forvia automatisme Maroc',
    'Maghreb Steel automaticien Maroc',
    'Cosumar automatisme recrutement',
    'Managem instrumentation Maroc emploi',
    'Lafarge automatisme Maroc recrutement',
    'Nareva technicien automatisme Maroc',
    'Ciments du Maroc maintenance automatisme',
    '"automaticien débutant" Maroc',
    '"automaticien junior" Maroc',
    '"technicien automatisme débutant" Maroc',
    '"ingénieur automatisme junior" Maroc',
    '"technicien PLC" Maroc',
    '"technicien API" Maroc',
    '"technicien SCADA" Maroc',
    '"technicien supervision industrielle" Maroc',
    '"technicien GTC" Maroc',
    '"technicien GTB" Maroc',
    '"technicien régulation" Maroc',
    '"instrumentiste industriel" Maroc',
    '"technicien process automatisme" Maroc',
    '"technicien électrotechnique automatisme" Maroc',
    '"automaticien maintenance industrielle" Maroc',
    '"responsable automatisme" Maroc',
    '"ingénieur instrumentation" Maroc',
    '"technicien instrumentation" Maroc',
    '"technicien robotique industrielle" Maroc',
    '"roboticien industriel" Maroc'
]

# ==========================================
# SEARCH TERMS BY DOMAIN
# ==========================================

TERMS = {
    "automatisme": [
        '"automaticien" Maroc emploi',
        '"automatisme industriel" Maroc recrutement',
        'PLC Siemens SCADA technicien Maroc',
        '"ingénieur automatisme" Maroc',
        '"technicien automatisme" Maroc',
        'site:ma.linkedin.com/jobs/view automaticien Maroc',
        'site:ma.indeed.com/viewjob automaticien Maroc'
    ] + AUTOMATISME_EXTRA_TERMS,

    "electrique": [
        '"électricien industriel" Maroc emploi',
        '"génie électrique" Maroc recrutement',
        'électrotechnique électromécanique Maroc',
        '"technicien électricité" Maroc',
        '"ingénieur électrique" Maroc',
        'site:ma.linkedin.com/jobs/view électricien Maroc',
        'site:ma.indeed.com/viewjob électricien Maroc',
        '"technicien électricité industrielle" Maroc',
        '"ingénieur électrotechnique" Maroc',
        '"technicien électromécanique" Maroc',
        '"technicien courant fort" Maroc',
        '"technicien courant faible" Maroc',
        '"technicien haute tension" Maroc',
        '"technicien basse tension" Maroc',
        '"bureau études électriques" Maroc',
        '"technicien photovoltaïque" Maroc',
        '"ingénieur photovoltaïque" Maroc',
        '"électricien industriel junior" Maroc',
        '"technicien électrique débutant" Maroc',
        '"ingénieur génie électrique junior" Maroc',
        '"technicien panneaux solaires" Maroc',
        '"chargé études électriques" Maroc',
        '"installation électrique industrielle" Maroc'
    ],

    "maintenance": [
        '"technicien maintenance" industrielle Maroc',
        '"maintenance industrielle" recrutement Maroc',
        'instrumentation électromécanicien Maroc',
        '"ingénieur maintenance" Maroc',
        '"responsable maintenance" Maroc',
        'site:ma.linkedin.com/jobs/view maintenance industrielle Maroc',
        'site:ma.indeed.com/viewjob maintenance industrielle Maroc',
        '"technicien maintenance junior" Maroc',
        '"technicien maintenance débutant" Maroc',
        '"agent maintenance industrielle" Maroc',
        '"ingénieur fiabilité" Maroc',
        '"technicien méthodes maintenance" Maroc',
        '"technicien process" Maroc emploi',
        '"technicien mécanique industrielle" Maroc',
        '"technicien hydraulique" Maroc',
        '"technicien pneumatique" Maroc',
        '"technicien GMAO" Maroc',
        '"superviseur maintenance" Maroc',
        '"chef équipe maintenance" Maroc',
        '"maintenance préventive" Maroc recrutement',
        '"technicien production industrielle" Maroc',
        '"technicien utilités" Maroc',
        '"technicien maintenance usine" Maroc'
    ],

    "automobile": [
        '"câblage automobile" Maroc emploi',
        'automobile mécatronique Maroc recrutement',
        '"technicien automobile" Maroc',
        '"ingénieur automobile" Maroc',
        'injection plastique assemblage automobile Maroc',
        'site:ma.linkedin.com/jobs/view automotive Maroc',
        'site:ma.indeed.com/viewjob automotive Maroc',
        '"technicien câblage automobile" Maroc',
        '"technicien faisceaux électriques" Maroc',
        '"ingénieur méthodes automobile" Maroc',
        '"technicien méthodes automobile" Maroc',
        '"superviseur production automobile" Maroc',
        '"technicien qualité automobile" Maroc',
        '"ingénieur qualité automobile" Maroc',
        '"technicien injection plastique" Maroc',
        '"régleur injection plastique" Maroc',
        '"technicien assemblage automobile" Maroc',
        '"ingénieur mécatronique" Maroc',
        '"technicien mécatronique" Maroc',
        '"technicien process automobile" Maroc',
        '"wire harness" Morocco jobs',
        '"automotive engineer" Morocco',
        '"technicien production automobile" Maroc'
    ]
}

# ==========================================
# ADDITIONAL PLATFORMS
# ==========================================

PLATFORM_TERMS = {
    "all": [
        'site:rekrute.com Maroc emploi technicien ingénieur',
        'site:emploi.ma Maroc recrutement industrie',
        'site:marocannonces.com emploi Maroc technicien',
        'site:novojob.com Maroc recrutement ingénieur',
        'site:amaljob.ma Maroc emploi technicien',
        'site:anapec.org Maroc offres emploi',
        'site:stagiaires.ma Maroc stage PFE ingénieur',
        'site:jobsquare.ma Maroc emploi industrie',
        'site:forceemploi.ma Maroc recrutement',
        'site:marocemploi.net Maroc offres emploi',
        'site:ma.talent.com Maroc technicien ingénieur',
        'site:optioncarriere.ma Maroc emploi industrie',
        'site:emploi-public.ma Maroc recrutement technique',
        'site:jobrapido.com Maroc technicien',
        'site:careerjet.ma Maroc emploi industrie',
        'site:jooble.org Maroc technicien ingénieur'
    ],

    "automatisme": [
        'site:rekrute.com automaticien Maroc',
        'site:emploi.ma automaticien Maroc',
        'site:marocannonces.com automaticien Maroc',
        'site:novojob.com automaticien Maroc',
        'site:amaljob.ma automatisme industriel',
        'site:anapec.org automaticien Maroc',
        'site:ma.talent.com automaticien Maroc',
        'site:optioncarriere.ma ingénieur automatisme Maroc',
        'site:jobsquare.ma automatisme Maroc',
        'site:stagiaires.ma automatisme ingénieur Maroc',
        'site:forceemploi.ma automaticien Maroc',
        'site:marocemploi.net automatisme Maroc',
        'site:emploi-public.ma automatisme Maroc',
        'site:careerjet.ma automaticien Maroc',
        'site:jobrapido.com automaticien Maroc',
        'site:jooble.org automaticien Morocco',
        'site:rekrute.com PLC Siemens Maroc',
        'site:emploi.ma technicien instrumentation Maroc',
        'site:ma.linkedin.com/jobs automaticien Maroc',
        'site:ma.indeed.com automaticien Maroc'
    ],

    "electrique": [
        'site:rekrute.com électricien industriel Maroc',
        'site:emploi.ma génie électrique Maroc',
        'site:marocannonces.com électricien industriel',
        'site:novojob.com électromécanicien Maroc',
        'site:amaljob.ma technicien électricité Maroc',
        'site:anapec.org électricien Maroc',
        'site:ma.talent.com ingénieur électrique Maroc',
        'site:optioncarriere.ma électrotechnique Maroc',
        'site:jobsquare.ma électricité industrielle Maroc',
        'site:stagiaires.ma génie électrique Maroc',
        'site:forceemploi.ma électricien industriel Maroc',
        'site:marocemploi.net électromécanicien Maroc',
        'site:emploi-public.ma électricité Maroc',
        'site:careerjet.ma électricien industriel Maroc',
        'site:jobrapido.com électricien Maroc',
        'site:jooble.org electrical engineer Morocco'
    ],

    "maintenance": [
        'site:rekrute.com technicien maintenance Maroc',
        'site:emploi.ma maintenance industrielle Maroc',
        'site:marocannonces.com technicien maintenance Maroc',
        'site:novojob.com maintenance industrielle Maroc',
        'site:amaljob.ma technicien maintenance Maroc',
        'site:anapec.org maintenance industrielle Maroc',
        'site:ma.talent.com technicien maintenance Maroc',
        'site:optioncarriere.ma ingénieur maintenance Maroc',
        'site:jobsquare.ma maintenance industrielle Maroc',
        'site:stagiaires.ma maintenance industrielle Maroc',
        'site:forceemploi.ma maintenance industrielle Maroc',
        'site:marocemploi.net technicien maintenance Maroc',
        'site:emploi-public.ma technicien maintenance Maroc',
        'site:careerjet.ma technicien maintenance Maroc',
        'site:jobrapido.com maintenance industrielle Maroc',
        'site:jooble.org maintenance technician Morocco'
    ],

    "automobile": [
        'site:rekrute.com automobile mécatronique Maroc',
        'site:emploi.ma câblage automobile Maroc',
        'site:marocannonces.com technicien automobile Maroc',
        'site:novojob.com automotive Maroc',
        'site:amaljob.ma câblage automobile Maroc',
        'site:anapec.org industrie automobile Maroc',
        'site:ma.talent.com automotive Maroc',
        'site:optioncarriere.ma ingénieur automobile Maroc',
        'site:jobsquare.ma automobile Maroc',
        'site:stagiaires.ma automobile mécatronique Maroc',
        'site:forceemploi.ma automobile Maroc',
        'site:marocemploi.net câblage automobile Maroc',
        'site:careerjet.ma automobile Maroc',
        'site:jobrapido.com automobile Morocco',
        'site:jooble.org automotive Morocco'
    ]
}

# ==========================================
# FILTER CONFIGURATION
# ==========================================

BAD_WORDS = [
    "volontariat", "volunteer", "immigration",
    "visa", "cueilleur", "agricole", "agriculture",
    "barber", "coiffeur", "auxiliaire de vie",
    "travailler au canada", "travail en france"
]

MOROCCO = [
    "maroc", "morocco", "casablanca", "rabat", "safi",
    "settat", "marrakech", "agadir", "tanger", "tangier",
    "kenitra", "kénitra", "fes", "fès", "meknes",
    "meknès", "el jadida", "nouaceur", "mohammedia",
    "berrechid", "bouskoura", "sale", "salé", "temara",
    "oujda", "tetouan", "khouribga", "jorf lasfar",
    "beni mellal", "nador"
]

CITIES = [
    "casablanca", "rabat", "safi", "settat", "marrakech",
    "agadir", "tanger", "kenitra", "fes", "meknes",
    "el jadida", "nouaceur", "mohammedia", "berrechid",
    "bouskoura", "sale", "temara", "oujda", "tetouan",
    "khouribga", "jorf lasfar", "beni mellal", "nador"
]

EMAIL_RE = re.compile(
    r"[A-Z0-9._%+-]+@[A-Z0-9.-]+\.[A-Z]{2,}",
    re.I
)

# ==========================================
# TEXT FUNCTIONS
# ==========================================

def normalize(value):
    value = html.unescape(str(value or ""))
    value = re.sub(r"<[^>]+>", " ", value)
    value = unicodedata.normalize("NFD", value)
    value = "".join(
        c for c in value
        if unicodedata.category(c) != "Mn"
    )
    value = value.lower()
    return re.sub(r"\s+", " ", value).strip()


def clean(value):
    value = html.unescape(str(value or ""))

    value = re.sub(
        r"<script\b[^>]*>.*?</script>",
        " ",
        value,
        flags=re.I | re.S
    )

    value = re.sub(
        r"<style\b[^>]*>.*?</style>",
        " ",
        value,
        flags=re.I | re.S
    )

    value = re.sub(r"<[^>]+>", " ", value)
    return re.sub(r"\s+", " ", value).strip()


def get_date(entry):
    parsed = (
        entry.get("published_parsed")
        or entry.get("updated_parsed")
    )

    if parsed:
        try:
            return datetime(
                *parsed[:6],
                tzinfo=timezone.utc
            )
        except Exception:
            pass

    raw = entry.get("published") or entry.get("updated")

    if raw:
        try:
            dt = parsedate_to_datetime(raw)

            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=timezone.utc)

            return dt.astimezone(timezone.utc)

        except Exception:
            pass

    return None


def recent(dt):
    if not dt:
        return False

    now = datetime.now(timezone.utc)

    return (
        now - timedelta(hours=HOURS_LIMIT)
        <= dt
        <= now + timedelta(minutes=5)
    )


def is_morocco(text):
    n = normalize(text)
    return any(normalize(x) in n for x in MOROCCO)


def is_bad(text):
    n = normalize(text)
    return any(normalize(x) in n for x in BAD_WORDS)


def matches_domain(text, domain):
    if domain == "all":
        return True

    keywords = KEYWORDS.get(domain, [])

    if not keywords:
        return True

    n = normalize(text)

    return any(
        normalize(word) in n
        for word in keywords
    )


def matches_keyword(text, keyword):
    if not keyword:
        return True

    n = normalize(text)
    words = normalize(keyword).split()

    return all(
        word in n
        for word in words
        if len(word) > 1
    )


def detect_location(text):
    n = normalize(text)

    for city in CITIES:
        if normalize(city) in n:
            return city.title() + ", Maroc"

    return "Maroc"


def detect_email(text):
    for email in EMAIL_RE.findall(text or ""):
        email = email.lower().strip(".,;:()[]{}<>")

        if not any(x in email for x in [
            "example.com", "test.com",
            "sentry.io", "wixpress.com", "domain.com"
        ]):
            return email

    return ""


# ==========================================
# EMAIL EXTRACTION FROM ORIGINAL JOB PAGE
# ==========================================

def extract_page_email(url):
    try:
        response = requests.get(
            url,
            headers=HEADERS,
            timeout=EMAIL_TIMEOUT,
            allow_redirects=True
        )

        if response.status_code != 200:
            return ""

        page = response.text

        mailto_links = re.findall(
            r"""mailto:([^"'? >]+)""",
            page,
            flags=re.I
        )

        for item in mailto_links:
            found = detect_email(item)
            if found:
                return found

        page_text = html.unescape(page)

        page_text = re.sub(
            r'<script\b[^>]*>.*?</script>',
            ' ',
            page_text,
            flags=re.I | re.S
        )

        page_text = re.sub(
            r'<style\b[^>]*>.*?</style>',
            ' ',
            page_text,
            flags=re.I | re.S
        )

        found = detect_email(page_text)

        if found:
            return found

        page_text = re.sub(
            r'\s*(\[at\]|\(at\)|\sat\s)\s*',
            '@',
            page_text,
            flags=re.I
        )

        page_text = re.sub(
            r'\s*(\[dot\]|\(dot\)|\sdot\s)\s*',
            '.',
            page_text,
            flags=re.I
        )

        return detect_email(page_text)

    except Exception as error:
        print("Email extraction error:", url, error)
        return ""


def enrich_jobs_with_emails(jobs):
    candidates = [
        job for job in jobs
        if not job.get("email") and job.get("url")
    ]

    candidates.sort(
        key=lambda x: x["date_object"],
        reverse=True
    )

    candidates = candidates[:MAX_EMAIL_CHECKS]

    if not candidates:
        return

    print(
        "Recherche des emails dans",
        len(candidates),
        "pages originales..."
    )

    with ThreadPoolExecutor(
        max_workers=EMAIL_WORKERS
    ) as pool:

        tasks = {
            pool.submit(
                extract_page_email,
                job["url"]
            ): job
            for job in candidates
        }

        for future in as_completed(tasks):
            job = tasks[future]

            try:
                found_email = future.result()

                if found_email:
                    job["email"] = found_email
                    print(
                        "Email trouvé:",
                        found_email,
                        "|",
                        job["title"]
                    )

            except Exception as error:
                print("Erreur email:", error)


# ==========================================
# SEARCH URL GENERATOR
# ==========================================

def search_urls(domain, keyword):

    if domain == "all":
        terms = (
            list(ALL_TERMS)
            + list(PLATFORM_TERMS["all"])
        )
    else:
        terms = (
            list(TERMS[domain])
            + list(PLATFORM_TERMS[domain])
        )

    if keyword:
        terms.insert(0, f'"{keyword}" Maroc emploi')

    sources = list(RSS_SOURCES)

    for term in terms:

        google_query = f"({term}) when:2d"

        google_url = (
            "https://news.google.com/rss/search?q="
            + quote_plus(google_query)
            + "&hl=fr&gl=MA&ceid=MA%3Afr"
        )

        bing_url = (
            "https://www.bing.com/news/search?format=rss&q="
            + quote_plus(term + " Morocco")
        )

        sources.append({
            "name": "Google News",
            "url": google_url
        })

        sources.append({
            "name": "Bing News",
            "url": bing_url
        })

    unique = {}

    for source in sources:
        unique[source["url"]] = source

    return list(unique.values())


# ==========================================
# BASE RSS SOURCES
# ==========================================

RSS_SOURCES = [
    {"name": "Dreamjob", "url": "https://www.dreamjob.ma/feed/"},
    {"name": "iJob", "url": "https://ijob.ma/feed/"},
    {"name": "Jawb", "url": "https://jawb.ma/rss.xml"}
]

ALL_TERMS = [
    'emploi recrutement technicien ingénieur Maroc',
    '"offre emploi" industrie Maroc',
    'site:ma.linkedin.com/jobs/view Maroc technicien OR ingénieur',
    'site:ma.indeed.com/viewjob Maroc technicien OR ingénieur',
    '"technicien industriel" Maroc recrutement',
    '"ingénieur industriel" Maroc emploi',
    '"technicien débutant" industrie Maroc',
    '"ingénieur junior" industrie Maroc',
    '"technicien supérieur" Maroc industrie',
    '"Bac+2" technicien industrie Maroc emploi',
    '"Bac+3" technicien industrie Maroc recrutement',
    '"Bac+5" ingénieur industrie Maroc emploi'
]

# ==========================================
# FETCH RSS SOURCE
# ==========================================

def fetch_source(source):
    jobs = []

    try:
        response = requests.get(
            source["url"],
            headers=HEADERS,
            timeout=TIMEOUT
        )

        response.raise_for_status()

        feed = feedparser.parse(response.content)

        for entry in feed.entries:

            title = clean(entry.get("title", ""))

            description = clean(
                entry.get("summary", "")
                or entry.get("description", "")
            )

            url = entry.get("link", "")
            dt = get_date(entry)

            if not title or not url or not recent(dt):
                continue

            combined = title + " " + description

            if is_bad(combined):
                continue

            if not is_morocco(combined):
                continue

            publisher = entry.get("source", {})

            if isinstance(publisher, dict):
                publisher = publisher.get("title", "")

            publisher = clean(publisher) or source["name"]

            jobs.append({
                "title": title,
                "description": description,
                "url": url,
                "date_object": dt,
                "source": publisher,
                "email": detect_email(combined)
            })

        with status_lock:
            source_status[source["name"]] = (
                "résultats trouvés" if jobs
                else "aucun résultat récent"
            )

    except Exception as error:
        with status_lock:
            source_status[source["name"]] = "inaccessible"

        print("Erreur source:", source["name"], error)

    return jobs


# ==========================================
# LINKEDIN AND INDEED SEARCH LINKS
# ==========================================

def direct_search_links(domain, keyword):

    terms = {
        "all": "emploi technicien ingénieur",
        "automatisme": (
            "automaticien automatisme industriel PLC "
            "Siemens Schneider instrumentation SCADA"
        ),
        "electrique": "électricien industriel électrotechnique",
        "maintenance": "technicien maintenance industrielle",
        "automobile": "automobile mécatronique câblage"
    }

    query = terms.get(domain, terms["all"])

    if keyword:
        query += " " + keyword

    linkedin = (
        "https://www.linkedin.com/jobs/search/?keywords="
        + quote_plus(query)
        + "&location=Morocco&f_TPR=r172800&sortBy=DD"
    )

    indeed = (
        "https://ma.indeed.com/jobs?q="
        + quote_plus(query)
        + "&l=Maroc&fromage=2&sort=date"
    )

    return [
        {
            "title": "Consulter les offres LinkedIn",
            "company": "LinkedIn Jobs",
            "location": "Maroc",
            "description": "Ouvrir les annonces LinkedIn publiées récemment.",
            "email": "",
            "url": linkedin,
            "published_label": "Recherche directe",
            "source": "LinkedIn"
        },
        {
            "title": "Consulter les offres Indeed",
            "company": "Indeed Maroc",
            "location": "Maroc",
            "description": "Ouvrir les annonces Indeed publiées récemment.",
            "email": "",
            "url": indeed,
            "published_label": "Recherche directe",
            "source": "Indeed"
        }
    ]


# ==========================================
# COLLECT JOBS
# ==========================================

def collect_jobs(domain, keyword):
    global source_status

    source_status = {}

    sources = search_urls(domain, keyword)
    collected = []

    print("\n================================")
    print("JOBFINDER ATSII - SEARCH")
    print("Domain:", domain)
    print("Keyword:", keyword)
    print("Sources:", len(sources))
    print("================================\n")

    with ThreadPoolExecutor(
        max_workers=MAX_WORKERS
    ) as pool:

        futures = [
            pool.submit(fetch_source, source)
            for source in sources
        ]

        for future in as_completed(futures):
            try:
                collected.extend(future.result())
            except Exception as error:
                print("Erreur collecte:", error)

    print("Total RSS collected:", len(collected))

    unique = {}

    for job in collected:
        key = job["url"].split("#")[0].rstrip("/")

        if key not in unique:
            unique[key] = job
        elif job["date_object"] > unique[key]["date_object"]:
            unique[key] = job

    filtered_jobs = []

    for job in unique.values():

        text = (
            job["title"] + " "
            + job["description"] + " "
            + job["source"]
        )

        if is_bad(text):
            continue

        if not is_morocco(text):
            continue

        if not matches_domain(text, domain):
            continue

        if not matches_keyword(text, keyword):
            continue

        filtered_jobs.append(job)

    enrich_jobs_with_emails(filtered_jobs)

    results = []

    for job in filtered_jobs:

        dt = job["date_object"]

        results.append({
            "title": job["title"],
            "company": job["source"],
            "location": detect_location(
                job["title"] + " " + job["description"]
            ),
            "description": job["description"][:900],
            "email": job["email"],
            "url": job["url"],
            "date": dt.strftime("%Y-%m-%d %H:%M"),
            "published_label": dt.astimezone().strftime(
                "%d/%m/%Y à %H:%M"
            ),
            "source": job["source"]
        })

    results.sort(
        key=lambda x: x["date"],
        reverse=True
    )

    results = results[:MAX_RESULTS]

    print("Final real announcements:", len(results))
    print(
        "Announcements with email:",
        sum(1 for job in results if job["email"])
    )

    return results + direct_search_links(domain, keyword)


# ==========================================
# CACHE
# ==========================================

def get_jobs(domain, keyword):

    key = (domain, keyword.lower().strip())
    now = time.time()

    with cache_lock:
        saved = cache.get(key)

        if saved and now - saved["time"] < CACHE_SECONDS:
            return saved["jobs"]

    jobs = collect_jobs(domain, keyword)

    with cache_lock:
        cache[key] = {
            "time": now,
            "jobs": jobs
        }

    return jobs


# ==========================================
# HOME
# ==========================================

@app.route("/")
def home():
    return render_template("index.html")


# ==========================================
# API JOBS
# ==========================================

@app.route("/api/jobs")
def api_jobs():

    domain = request.args.get(
        "domain", "all"
    ).lower().strip()

    keyword = request.args.get(
        "keyword", ""
    ).strip()

    try:
        page = max(
            1,
            int(request.args.get("page", 1))
        )
    except (TypeError, ValueError):
        page = 1

    allowed = [
        "all",
        "automatisme",
        "electrique",
        "maintenance",
        "automobile"
    ]

    if domain not in allowed:
        domain = "all"

    try:
        jobs = get_jobs(domain, keyword)

        total = len(jobs)
        pages = (total + PER_PAGE - 1) // PER_PAGE
        start = (page - 1) * PER_PAGE

        return jsonify({
            "jobs": jobs[start:start + PER_PAGE],
            "total": total,
            "page": page,
            "pages": pages,
            "total_pages": pages,
            "per_page": PER_PAGE,
            "hours_limit": HOURS_LIMIT,
            "updated_at": datetime.now().astimezone().strftime(
                "%d/%m/%Y %H:%M:%S"
            ),
            "sources": source_status
        })

    except Exception as error:
        app.logger.exception("Erreur API jobs")

        return jsonify({
            "jobs": [],
            "total": 0,
            "page": 1,
            "pages": 0,
            "total_pages": 0,
            "per_page": PER_PAGE,
            "hours_limit": HOURS_LIMIT,
            "updated_at": datetime.now().astimezone().strftime(
                "%d/%m/%Y %H:%M:%S"
            ),
            "sources": source_status,
            "error": str(error)
        }), 500


# ==========================================
# API SOURCES
# ==========================================

@app.route("/api/sources")
def api_sources():

    return jsonify({
        "hours_limit": HOURS_LIMIT,
        "sources": source_status,
        "note": (
            "Recherche via RSS et résultats indexés. "
            "LinkedIn et Indeed disposent aussi de liens directs. "
            "Il ne s'agit pas de connexions API directes."
        )
    })


# ==========================================
# REFRESH CACHE
# ==========================================

@app.route("/api/refresh")
def api_refresh():

    with cache_lock:
        cache.clear()

    return jsonify({
        "ok": True,
        "message": "Cache vidé. Relancez la recherche."
    })


# ==========================================
# HEALTH CHECK
# ==========================================

@app.route("/health")
def health():

    return jsonify({
        "ok": True,
        "app": "JobFinder ATSII"
    })


# ==========================================
# RUN APPLICATION
# ==========================================

if __name__ == "__main__":

    print("================================")
    print("JOBFINDER ATSII")
    print("Recherche des dernières 48 heures")
    print("Automatisme - recherche élargie")
    print("4 domaines professionnels")
    print("Extraction des emails")
    print("http://127.0.0.1:5000")
    print("================================")

    app.run(
        host="127.0.0.1",
        port=5000,
        debug=False,
        threaded=True
    )
