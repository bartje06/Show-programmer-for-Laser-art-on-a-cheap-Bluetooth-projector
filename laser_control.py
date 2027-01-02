"""Laser Control: a show programmer for LightElf TD5322A Bluetooth laser projectors.

Start it from this folder with start.bat, or:  python laser_control.py
The window opens in Edge or Chrome. Everything stays on this computer.
Code comments are in Dutch; the interface is in English and Dutch.

MIT License, see LICENSE. Built on github.com/amirldn/lightelf-td5322a-ble-laser-projector.
"""
import argparse
import asyncio
import base64
import ctypes
import datetime as dt
import hashlib
import http.client
import io
import ipaddress
import json
import math
import os
import random
import re
import secrets
import socket
import subprocess
import sys
import threading
import time
import unicodedata
import webbrowser
import zipfile
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from urllib.parse import parse_qs, unquote, urlsplit

from bleak import BleakScanner
from bleak.exc import BleakDeviceNotFoundError, BleakError

from lightelf import art, show
from lightelf.calibration import settings_with
from lightelf.client import LaserClient
from lightelf.hershey import load_font, render_text_segments
from lightelf.native import EFFECTS_PER_FAMILY, effect_commands
from lightelf.program import GROUP_COUNTS, MAX_SCENES, Scene, addressable, enter_command, scenes_command
from lightelf.protocol import mode_command, parse_device_state, power_command, query_command
from shows import choreo, icons

DEVICE_NAME = "TD5322A"  # begin van de bluetooth-naam van de laser
MAX_POINTS = 160       # meer punten per tekening geeft vervorming
MAX_SCROLL_BYTES = 600  # langere scrolltekst bleef op de laser leeg
ROOT = Path(__file__).resolve().parent
OWN_SHOW = ROOT / "eigen_show.json"
OWN_GRID = ROOT / "eigen_raster.json"
LOG_FILE = ROOT / "eigen_log.txt"            # wat er naar de laser ging, om problemen uit te zoeken
LASER_FILE = ROOT / "eigen_laser.json"       # het adres van de laser, na de eerste keer zoeken
ILD_FILE = ROOT / "eigen_ild.json"           # gekozen plaatjes uit een eigen ILD-set, alleen op deze computer
DATA_FILE = ROOT / "figures.json"            # figuren en aftelshow uit het project van amirldn, kant en klaar
ON = power_command(True, cmd_new_type=False)
OFF = power_command(False, cmd_new_type=False)

COLORS = {"rood": 1, "groen": 2, "blauw": 3, "geel": 4, "cyaan": 5, "paars": 6, "wit": 7}
FAMILIES = {"lijnen": "line", "animaties": "animation", "kerst": "christmas", "outdoor": "outdoor"}
FIGURES = {"lijnen": "lines", "cirkels en spiralen": "arcs", "grote stippen": "bright_dots", "stippen": "dots",
           "kerst": "christmas", "animaties 1": "animation_a", "animaties 2": "animation_b"}
# Wat deze laser bij elk nummer echt laat zien, nagegaan met een webcam. De nummering in de app klopt hiervoor niet.
FIGURE_NAMES = {group: names.split("|") for group, names in {
    "lijnen": "streep|schuine streep|korte streep|korte schuine streep|trap|twee strepen|twee streepjes|drie streep"
        "jes|zes streepjes|acht streepjes|tien streepjes|dertien streepjes|aflopende streepjes|staande streep"
        "|stippellijn|hekje|open kruis|drie stralen|plus|kruis|vijf stralen|driehoek|vierkant|ruit|achthoek|d"
        "ikke balk|vier hoeken|ninjaster|molen met vijf wieken|vijfpuntige ster|achtpuntige ster|twaalfpuntig"
        "e ster|windmolen|ventilator|losse balken|drie blokken|zandloper|vier blokjes|rij blokjes|lange balk|"
        "trapje|V-trap|blokje|twee blokjes|zigzag|grote zigzag|fijne zigzag|vierkante spiraal",
    "cirkels en spiralen": "ring|tweede ring|kleine ring|middelgrote ring|halter|drie ringen|vier ringen|zes ringen|ringen in de"
        " hoeken|ringenboog|klein rondje|vier ringen in een boog|onderbroken ring|drie bogen|vier bogen|twee "
        "bogen|nog twee bogen|halve cirkel|dubbele boog|spiraal|spiralenhalter|drie spiralen|rij spiralen|spi"
        "ralenboog|golf|rustige golf|staande golf|drie golven|zaagblad|scherven|acht cirkels|zonnester|hart|b"
        "loemenmolen|tornado|muzieknoot|open bloem|propeller|bloemblad|twee sikkels|hoge boog|staand streepje"
        "|stippenring|sterschild|klein bloempje",
    "grote stippen": "lichtpunt|lichtpunt 2|korte stippenlijn|vier lichtpunten|stippenlijn 1|stippenlijn 2|stippenlijn 3|s"
        "tippenlijn 4|stippenlijn 5|twee stippenlijnen|stippentrap|stippengolf|fijne stippengolf|losse stippe"
        "nbalken|stippenvierkant|stippenvijfhoek|stippenveelhoek|open stippenring|twee stippenbogen|stippenbo"
        "og|kwart stippenboog",
    "animaties 1": "maan met bolletjes|twee figuurtjes|kruipend dier|flamingo|struisvogel|vogel op tak|adelaar op tak|re"
        "nnende panter|dier met gewei|drie straaljagers|draak|tuimelaar|kalender|vliegende persoon|springend "
        "dier|rennende vrouw|zwemmend dier|voorovergebogen man|wandelende cowboy|vleermuis|vogel met veren|ko"
        "meet|snelle auto|inktvis|kwal|zittende man|bloem|lelie|twee toekans|samoerai|paddenstoel|twee paarde"
        "n|walvis|zwemmende inktvis|dansgroep|kameel bij de piramides|zwemmende zwanen|grote vogel|drie vleer"
        "muizen|stralenkrans|beer|man op stoel|poppetje met bloemen|clown|aap|vechter|spinnenweb|rookkringen|"
        "vonk|hoofd met stralen|draaiende ketting",
    "animaties 2": "dier met hoorns|pinguin|dansende vrouw|springer|lopend figuurtje|sfinx|regenboogje|danser|gitarist|g"
        "itarist 2|danser en gitarist|danser 2|danser 3|gitarist 3",
    "animaties": "|bliksem|adelaar op tak|leeuw met vleugels|vliegtuig|tulp gaat open|dansende man|rennende panter|kam"
        "eel bij de piramides|vogel met tak|drie vleermuizen|slang|bokser|dolfijn|draaiende wereldbol|flaming"
        "o|drie straaljagers|drie stralen omhoog|struisvogel|papegaai|dier met gewei|tuimelaar|kalender|vlieg"
        "ende persoon|man met knots|klappende danser|lopen en draaien|vleermuis|snelle auto|inktvis|kwal|zitt"
        "ende man|lelie|twee toekans|samoerai|paddenstoel|walvis|zwemmende inktvis|zwemmende zwanen|beer|spri"
        "ngend figuurtje|aap|spinnenweb|hoofd met stralen|vonk|draaiende ketting|dier met hoorns|lopend figuu"
        "rtje|regenboogje|danser en gitarist|sfinx",
}.items()}
# Beweging die de laser zelf uitvoert: {kanaal: waarde}
MOTIONS = {"geen": {}, "draaien": {6: 150}, "munt": {8: 190}, "kantelen": {7: 190}, "zoomen": {7: 170, 8: 170},
           "golven": {11: 120}}
EFFECT_MODES = {2, 3, 4, 5, 6, 7}            # alles wat de laser zelf laat bewegen
STROBES = {"strobe_cuts", "crackle"}       # niet in de feestshow: snel geflits


# ---------------------------------------------------------------- commando's

def select(mode, speed=50, **extra):
    return mode_command(mode=mode, color=9, size_percent=100, speed_percent=speed, distance_percent=50, **extra)


def clean_text(message):
    """Haalt accenten weg en weigert tekens die het laserlettertype niet kent."""
    plain = "".join(c for c in unicodedata.normalize("NFKD", message.strip()) if not unicodedata.combining(c))
    if not plain:
        raise ValueError("Typ eerst een tekst.")
    bad = sorted({c for c in plain if not " " <= c <= "~"})
    if bad:
        raise ValueError("Deze tekens kan de laser niet tekenen: " + " ".join(bad))
    return plain


def motion_values(name):
    values = [0] * 13
    for index, value in MOTIONS[name].items():
        values[index] = value
    return values


def text_layout(text, height):
    """Verdeelt een tekst over 1 tot 3 regels, zo dat de letters zo groot mogelijk worden: (hoogte, regels)."""
    words = clean_text(text).split()
    best = None
    for count in range(1, min(3, len(words)) + 1):
        for cuts in combinations(range(1, len(words)), count - 1):
            edges = [0, *cuts, len(words)]
            lines = [" ".join(words[a:b]) for a, b in zip(edges, edges[1:])]
            width = max(abs(p[0]) for line in lines for s in render_text_segments(line, "Futural", height=100)
                        for p in s) / 100
            size = min(height, art.PROJECTOR_LIMIT / max(width, 0.1), 2 * art.PROJECTOR_LIMIT / (1 + 1.5 * (count - 1)))
            if best is None or size > best[0] * 1.05:
                best = size, lines
    return best


def text_points(text, color, height, budget=MAX_POINTS, thin=False, coarse=False, count_only=False):
    if color == "regenboog":
        raise ValueError("Regenboog werkt alleen bij Scrollen.")
    size, lines = text_layout(text, height)
    strokes = []
    for index, line in enumerate(lines):
        middle = ((len(lines) - 1) / 2 - index) * 1.5 * size
        strokes += [[[x, y + middle] for x, y in simplify(s, size * (0.06 if coarse else 0.025))] for s in render_text_segments(line, "Futural", height=size)]
    # Netjes in het midden, en kleiner als staartletters (g, p) anders buiten beeld vallen.
    xs, ys = [x for s in strokes for x, _ in s], [y for s in strokes for _, y in s]
    middle_x, middle_y = (min(xs) + max(xs)) / 2, (min(ys) + max(ys)) / 2
    half = max(max(xs) - middle_x, max(ys) - middle_y, 1)
    shrink = min(1, (art.PROJECTOR_LIMIT - 2) / half)
    strokes = [[[(x - middle_x) * shrink, (y - middle_y) * shrink] for x, y in s] for s in strokes]
    for steps in (2,) if count_only else (6, 5, 4, 3, 2):
        points = art.to_points(strokes, COLORS[color], steps=steps, budget=100_000)
        if len(points) <= budget or count_only:
            return points
    if thin:
        return art.fit_point_budget(points, budget)
    raise ValueError("Deze tekst is te lang voor een beeld.")


def fits_card(text, height):
    alone = " " not in text                 # een los woord mag kleiner, liever dan het af te breken
    if text_layout(text, height)[0] < min(55 if alone else 100, height):
        return False
    try:
        text_points(text, "wit", height, budget=MAX_POINTS if alone else 130)
        return True
    except ValueError:
        return False


def scroll_a0(text, color):
    return build_scroll_a0(text, "Futural", 18.0, 5, None if color == "regenboog" else COLORS[color],
                           text_stop_time=True, text_decimal_time=True)


def split_text(message, fits):
    """Knipt tekst in stukken die passen. Elke nieuwe regel in het tekstvak begint een nieuw beeld."""
    pieces = []
    for line in message.splitlines():
        current = ""
        for word in clean_text(line).split() if line.strip() else []:
            if current and fits(f"{current} {word}"):
                current = f"{current} {word}"
                continue
            if current:
                pieces.append(current)
            while len(word) > 1 and not fits(word):       # een heel lang woord afbreken
                cut = next((n for n in range(len(word) - 1, 1, -1) if fits(word[:n] + "-")), 1)
                pieces.append(word[:cut] + "-")
                word = word[cut:]
            current = word
        if current:
            pieces.append(current)
    if not pieces:
        raise ValueError("Typ eerst een tekst.")
    return pieces


def scroll_commands(text, color, speed):
    text_mode = select(4, speed=speed, run_direction=255, arb_play=True)
    return [text_mode, scroll_a0(clean_text(text), color), text_mode]


def group_commands(family, speed, music):
    """Laat de laser zelf door een hele groep effecten lopen."""
    mode = {"lijnen": 2, "animaties": 3, "kerst": 5, "outdoor": 6}[family]
    return [select(mode, speed=speed, playback="sound" if music else "auto", sound_percent=50)]


def simplify(points, tolerance):
    """Douglas-Peucker: laat punten weg die bijna op een rechte lijn liggen."""
    if len(points) < 3:
        return points
    (x1, y1), (x2, y2) = points[0], points[-1]
    length = ((x2 - x1) ** 2 + (y2 - y1) ** 2) ** 0.5

    def distance(p):
        if length < 1e-6:
            return ((p[0] - x1) ** 2 + (p[1] - y1) ** 2) ** 0.5
        return abs((x2 - x1) * (y1 - p[1]) - (x1 - p[0]) * (y2 - y1)) / length
    index = max(range(1, len(points) - 1), key=lambda i: distance(points[i]))
    if distance(points[index]) <= tolerance:
        return [points[0], points[-1]]
    return simplify(points[:index + 1], tolerance)[:-1] + simplify(points[index:], tolerance)


def drawing_points(strokes):
    """strokes: [(kleurnummer, [(x, y), ...]), ...] in lasercoordinaten."""
    strokes = [(color, points) for color, points in strokes if len(points) > 1]
    if not strokes:
        raise ValueError("Teken eerst iets, of open een SVG.")
    for tolerance in (1, 2, 3, 5, 8, 12, 18, 25):
        points = []
        for color, line in strokes:
            line = [[round(x), round(y)] for x, y in simplify(line, tolerance)]
            points.append([*line[0], 0, 0])
            points += [[x, y, color, 0] for x, y in line[1:]]
        if len(points) <= MAX_POINTS:
            return points
    raise ValueError("Te veel losse lijnen voor de laser. Maak de tekening eenvoudiger.")


def points_to_strokes(points):
    strokes, start = [], None
    for x, y, color, _flag in points:
        if color == 0:
            start = (x, y)
        elif start is not None or not strokes or strokes[-1][0] != color:
            first = start or (strokes[-1][1][-1] if strokes else (x, y))
            strokes.append((color, [first, (x, y)]))
            start = None
        else:
            strokes[-1][1].append((x, y))
    return strokes


def figure_channels(rotate, flow):
    channels = {}
    if rotate:
        channels["rotate"] = 130 + round(rotate * 1.2)
    if flow:
        channels["flow"] = 130 + round(flow * 1.2)
    return channels


# ---------------------------------------------------------------- icoontjes
# Elk icoon is [(kleur, [(x, y), ...]), ...] in een vak van -100 tot 100.

def arc(cx, cy, rx, ry, start=0, end=360, count=24):
    return [(cx + rx * math.cos(math.radians(start + (end - start) * i / count)),
             cy + ry * math.sin(math.radians(start + (end - start) * i / count))) for i in range(count + 1)]


def face(*parts):
    return [("geel", arc(0, 0, 95, 95, 90, 450, 32)), *parts]


def star(cx, cy, outer, inner, tips=5):
    return [(cx + (inner if i % 2 else outer) * math.sin(math.pi * i / tips),
             cy + (inner if i % 2 else outer) * math.cos(math.pi * i / tips)) for i in range(2 * tips + 1)]


def heart_shape(cx, cy, size):
    return [(cx + size * math.sin(a) ** 3, cy + size / 16 * (13 * math.cos(a) - 5 * math.cos(2 * a)
             - 2 * math.cos(3 * a) - math.cos(4 * a))) for a in (math.pi + 2 * math.pi * i / 14 for i in range(15))]


def left_eye(top=45):
    return ("cyaan", [(-35, top), (-35, top - 28)])


def right_eye(top=45):
    return ("cyaan", [(35, top), (35, top - 28)])


SMILE = ("rood", arc(0, -5, 55, 50, 200, 340, 12))


def rays(cx, cy, inner, outer, colors, count=10):
    return [(colors[i % len(colors)], [(cx + r * math.cos(2 * math.pi * i / count),
                                        cy + r * math.sin(2 * math.pi * i / count)) for r in (inner, outer)])
            for i in range(count)]


def from_repo(name, main, accent):
    pair = (main, accent)
    return [(pair[min(role, 1)], [tuple(p) for p in stroke]) for role, stroke in getattr(icons, name)(0)]


ICONS = {
    "smiley": face(left_eye(), right_eye(), SMILE),
    "lachen": face(("cyaan", arc(-35, 20, 16, 18, 180, 0, 6)), ("cyaan", arc(35, 20, 16, 18, 180, 0, 6)),
                   ("rood", [*arc(0, -8, 58, 58, 180, 360, 14), (-58, -8)])),
    "knipoog": face(left_eye(), ("cyaan", [(20, 30), (52, 30)]), SMILE),
    "verliefd": face(("rood", heart_shape(-35, 28, 22)), ("rood", heart_shape(35, 28, 22)), SMILE),
    "cool": face(("blauw", [(-68, 40), (-10, 40), (-18, 10), (-58, 10), (-68, 40)]), ("blauw", [(-10, 40), (10, 40)]),
                 ("blauw", [(10, 40), (68, 40), (58, 10), (18, 10), (10, 40)]), SMILE),
    "verdrietig": face(left_eye(), right_eye(), ("blauw", arc(0, -65, 45, 35, 160, 20, 10))),
    "verbaasd": face(left_eye(), right_eye(), ("rood", arc(0, -40, 20, 24, 0, 360, 14))),
    "tong uit": face(left_eye(), right_eye(), ("cyaan", [(-50, -20), (50, -20)]),
                     ("rood", [(-5, -20), *arc(17, -45, 22, 25, 180, 360, 8), (39, -20)])),
    "hart": [("rood", heart_shape(0, 8, 92))],
    "ster": [("geel", star(0, -5, 98, 40))],
    "proost": [("cyaan", [(-75, 80), (-15, 60), (-50, -5), (-75, 80)]), ("cyaan", [(-50, -5), (-65, -75)]),
               ("cyaan", [(-90, -70), (-40, -82)]), ("geel", [(-68, 55), (-22, 40)]),
               ("cyaan", [(75, 80), (15, 60), (50, -5), (75, 80)]), ("cyaan", [(50, -5), (65, -75)]),
               ("cyaan", [(90, -70), (40, -82)]), ("geel", [(68, 55), (22, 40)]),
               ("wit", [(0, 75), (0, 98)]), ("wit", [(-12, 78), (-20, 95)]), ("wit", [(12, 78), (20, 95)])],
    "vuurwerk": [*rays(0, 25, 18, 70, ("rood", "geel", "groen", "cyaan", "paars"), 10), ("wit", [(0, 0), (-10, -95)])],
    "vuurpijl": from_repo("rocket", "rood", "geel"),
    "twaalf uur": [("cyaan", arc(0, 0, 95, 95, 90, 450, 32)), ("geel", [(0, 0), (0, 78)]), ("rood", [(-6, 0), (-6, 50)]),
                   ("wit", [(95, 0), (80, 0)]), ("wit", [(0, -95), (0, -80)]), ("wit", [(-95, 0), (-80, 0)])],
    "taart": [("paars", [(-80, -80), (80, -80), (80, -10), (-80, -10), (-80, -80)]),
              ("wit", [(-80, -30), (-53, -48), (-27, -30), (0, -48), (27, -30), (53, -48), (80, -30)]),
              *[("cyaan", [(x, -10), (x, 40)]) for x in (-45, 0, 45)],
              *[("geel", [(x, 48), (x - 9, 62), (x, 85), (x + 9, 62), (x, 48)]) for x in (-45, 0, 45)]],
    "cadeau": [("rood", [(-75, -85), (75, -85), (75, 30), (-75, 30), (-75, -85)]), ("geel", [(0, -85), (0, 30)]),
               ("geel", [(-75, -28), (75, -28)]), ("geel", [(0, 30), (-50, 80), (-60, 40), (0, 30)]),
               ("geel", [(0, 30), (50, 80), (60, 40), (0, 30)])],
    "kerstboom": [("groen", [(0, 70), (-35, 25), (-18, 25), (-55, -25), (-30, -25), (-75, -75), (75, -75), (30, -25),
                             (55, -25), (18, 25), (35, 25), (0, 70)]), ("geel", star(0, 84, 16, 7)),
                  ("rood", [(-12, -75), (-12, -98), (12, -98), (12, -75)])],
    "sneeuwvlok": [("cyaan", [(-95 * math.cos(math.radians(a)), -95 * math.sin(math.radians(a))),
                              (95 * math.cos(math.radians(a)), 95 * math.sin(math.radians(a)))]) for a in (30, 90, 150)],
    "muzieknoot": from_repo("note", "paars", "cyaan"),
    "zon": from_repo("sun", "geel", "rood"),
    "bliksem": from_repo("bolt", "geel", "wit"),
    "danser": from_repo("dancer", "groen", "paars"),
    "kersen": from_repo("cherry", "rood", "groen"),
    "doodshoofd": from_repo("skull", "wit", "rood"),
}
def polygon(count, turn=90, size=95):
    return [(size * math.cos(math.radians(turn + 360 * i / count)), size * math.sin(math.radians(turn + 360 * i / count)))
            for i in range(count + 1)]


def box(w, h):
    return [(-w, -h), (w, -h), (w, h), (-w, h), (-w, -h)]


SHAPES = {
    "horizontale lijn": [("groen", [(-125, 0), (125, 0)])],
    "verticale lijn": [("groen", [(0, -125), (0, 125)])],
    "schuine lijn": [("groen", [(-95, -95), (95, 95)])],
    "kruis": [("rood", [(-90, -90), (90, 90)]), ("rood", [(-90, 90), (90, -90)])],
    "plus": [("groen", [(-95, 0), (95, 0)]), ("groen", [(0, -95), (0, 95)])],
    "2 lijnen": [("cyaan", [(-125, y), (125, y)]) for y in (45, -45)],
    "3 lijnen": [(c, [(-125, y), (125, y)]) for c, y in (("rood", 70), ("groen", 0), ("blauw", -70))],
    "tralies": [("paars", [(x, -100), (x, 100)]) for x in (-100, -50, 0, 50, 100)],
    "raster": [("blauw", [(-90, y), (90, y)]) for y in (-90, -30, 30, 90)]
              + [("blauw", [(x, -90), (x, 90)]) for x in (-90, -30, 30, 90)],
    "cirkel": [("cyaan", arc(0, 0, 95, 95, 0, 360, 40))],
    "ovaal": [("cyaan", arc(0, 0, 120, 60, 0, 360, 40))],
    "ringen": [("rood", arc(0, 0, 95, 95, 0, 360, 36)), ("geel", arc(0, 0, 62, 62, 0, 360, 28)),
               ("groen", arc(0, 0, 30, 30, 0, 360, 18))],
    "halve cirkel": [("geel", [*arc(0, -45, 100, 100, 0, 180, 22), (100, -45)])],
    "vierkant": [("rood", box(85, 85))],
    "rechthoek": [("rood", box(120, 65))],
    "ruit": [("paars", polygon(4))],
    "driehoek": [("geel", polygon(3))],
    "vijfhoek": [("blauw", polygon(5))],
    "zeshoek": [("groen", polygon(6, 0))],
    "achthoek": [("wit", polygon(8, 22.5))],
    "golf": [("blauw", [(x, 50 * math.sin(x / 20)) for x in range(-125, 126, 5)])],
    "zigzag": [("geel", [(-120 + 40 * i, 45 if i % 2 else -45) for i in range(7)])],
    "waaier": [(c, [(0, -95), (x, 95)]) for c, x in zip(("rood", "geel", "groen", "cyaan", "paars"),
                                                        (-110, -55, 0, 55, 110))],
    "pijl": [("groen", [(-95, 0), (95, 0)]), ("groen", [(45, 45), (95, 0), (45, -45)])],
}
for angle in range(30, 390, 60):           # takjes van de sneeuwvlok
    a = math.radians(angle)
    ICONS["sneeuwvlok"].append(("wit", [(90 * math.cos(a - 0.3), 90 * math.sin(a - 0.3)),
                                        (55 * math.cos(a), 55 * math.sin(a)),
                                        (90 * math.cos(a + 0.3), 90 * math.sin(a + 0.3))]))


# ---------------------------------------------------------------- shows

# Een show is een lijst stappen, zo ook bewaard in een .json-bestand. Elke stap heeft "soort" en "seconden";
# de stap met "middernacht": true begint om 0:00.

def text_step(text, seconds, color="cyaan", height=300, motion="geen"):
    return {"soort": "tekst", "tekst": text, "kleur": color, "hoogte": height, "beweging": motion,
            "seconden": seconds}


def sequence_step(name, seconds):
    return {"soort": "reeks", "naam": name, "seconden": seconds}


def digits():
    colors = ["cyaan", "blauw", "paars", "groen", "cyaan", "geel", "groen", "geel", "rood", "wit"]
    return [text_step(str(10 - n), 1, color) for n, color in enumerate(colors)]


def dutch_steps():
    feast = {s["naam"]: s for s in feast_steps()}

    def look(name, seconds):
        return {**feast[name], "seconden": seconds}
    steps = [text_step("NOG 1 MINUUT", 6), look("sterschild", 12), look("dust devil", 12), text_step("30", 4, "geel"),
             look("achthoektunnel", 12), text_step("BIJNA!", 4, "paars", 180), *digits(),
             text_step("2027", 4, "geel"), look("snelle stralen", 5), text_step("GELUKKIG NIEUWJAAR", 7),
             look("zonnester", 7), text_step("2027", 7, "groen", motion="munt"), look("vierkante draaikolk", 8),
             text_step("PROOST!", 7, "geel"), look("bloemenmolen", 8), text_step("GELUKKIG NIEUWJAAR", 7, "paars"),
             look("kantelende spiraal", 10), text_step("2027", 10, "cyaan", motion="munt")]
    steps[16]["middernacht"] = True
    return steps


def clock_step(number, part, color, seconds, minutes=False):
    """Een groot getal in een ring die leegloopt. Weinig punten, dus rustig en helder. part: 1 = vol, 0 = leeg."""
    height = 190 if number > 9 else 230 if minutes else 280
    raised = 45 if minutes else 0
    digits_ = [[x, y + raised] + rest for x, y, *rest in text_points(str(number), color, height, 36, thin=True)]
    if minutes:
        digits_ += [[x, y - 165] + rest for x, y, *rest in text_points("MIN", "wit", 62, 20, thin=True)]
    count = max(2, round(20 * part))
    ring = drawing_points([(COLORS["cyaan" if color != "cyaan" else "blauw"],
                            arc(0, 0, 300, 300, 90, 90 - 360 * part, count))]) if part > 0 else []
    return {"soort": "tekening", "naam": f"klok {number}", "kanalen": {}, "seconden": seconds, "punten": [[round(p[0]), round(p[1]), *p[2:]] for p in (*ring, *digits_)]}


def long_dutch_steps():
    """Tien minuten aftellen in het Nederlands. Elke minuut een klok, daartussen heldere figuren met weinig punten."""
    emoji = {s["naam"]: s for s in emoji_steps()}

    def show_it(name, seconds, group, picture, **channels):
        return {**moving(name, (group, picture, 25, {"color": OWN, **channels})), "seconden": seconds}

    def word(text, color, seconds, **more):
        return {**text_step(text, seconds, color, **more), "zuinig": 60, "grof": True}
    cyan = 40
    oliebol = {"soort": "tekening", "naam": "oliebol", "kanalen": {}, "seconden": 3.75, "punten": drawing_points(
        [(COLORS["geel"], [((215 + 14 * math.sin(5 * a)) * math.cos(a), (190 + 12 * math.sin(4 * a)) * math.sin(a))
                           for a in (2 * math.pi * i / 36 for i in range(37))])]
        + [(COLORS["wit"], [(x, y), (x + 26, y + 12)]) for x, y in ((-90, 90), (20, 120), (95, 40), (-20, 20), (-120, -20), (50, -70), (-50, -110))])}

    def picture(name):
        return {**emoji[name], "seconden": 3.75}
    # per minuut: getal, kleur, drie figuren, plaatje, woord, drie figuren. Voor middernacht koel, daarna pas alle kleuren.
    minutes = [
        (10, "cyaan", [("horizon", "lines", 0, dict(color=BLUE, wave=140)), ("twee horizonnen", "lines", 5, dict(color=cyan)),
                       ("golvende horizon", "arcs", 24, dict(color=BLUE, hmove=140))],
         word("2027", "wit", 3.75), word("BIJNA!", "cyaan", 3.75),
         [("ring van licht", "arcs", 0, dict(color=cyan, vflip=145)), ("ruit", "lines", 23, dict(color=BLUE, rotate=160)),
          ("dansende ring", "arcs", 0, dict(color=VIOLET, hflip=145, vflip=160))]),
        (9, "blauw", [("spiraal", "arcs", 19, dict(color=cyan, rotate=170)), ("paarse golf", "lines", 0, dict(color=VIOLET, wave=165)),
                      ("achthoektunnel", "lines", 24, dict(color=BLUE, zoom=145, rotate=160))],
         picture("slapen"), word("WAKKER?", "geel", 3.75),
         [("vierkant", "lines", 22, dict(color=cyan, rotate=180)), ("sikkels", "arcs", 39, dict(color=VIOLET, rotate=185)),
          ("kruislicht", "lines", 19, dict(color=BLUE, rotate=190))]),
        (8, "paars", [("ventilator", "lines", 33, dict(color=cyan, rotate=190)), ("wervelwind", "arcs", 34, dict(color=WHITE, rotate=220, hmove=140)),
                      ("twee golven", "lines", 5, dict(color=VIOLET, wave=150))],
         oliebol, word("OLIEBOL?", "geel", 3.75),
         [("driehoek", "lines", 21, dict(color=GREEN, hflip=145, rotate=165)), ("vierkante draaikolk", "lines", 47, dict(color=cyan, rotate=190)),
          ("ninjaster", "lines", 27, dict(color=BLUE, rotate=200))]),
        (7, "cyaan", [("boog", "arcs", 17, dict(color=GREEN, rotate=175)), ("ringen", "arcs", 8, dict(color=cyan, rotate=195)),
                      ("horizon", "lines", 0, dict(color=GREEN, wave=170, flow=170))],
         picture("proost"), word("SCHENK IN!", "cyaan", 3.75),
         [("propeller", "arcs", 37, dict(color=VIOLET, rotate=205)), ("spiraal", "arcs", 19, dict(color=BLUE, rotate=200, hmove=145)),
          ("windmolen", "lines", 32, dict(color=cyan, rotate=205))]),
        (6, "groen", [("zigzag", "lines", 44, dict(color=VIOLET, hmove=150)), ("vijfpuntige ster", "lines", 29, dict(color=cyan, rotate=195)),
                      ("dansende ring", "arcs", 0, dict(color=GREEN, hflip=160, vflip=175))],
         word("2026", "blauw", 3.75, motion="kantelen"), word("DAG 2026!", "blauw", 3.75),
         [("twee horizonnen", "lines", 5, dict(flow=180)), ("achthoektunnel", "lines", 24, dict(zoom=155, flow=170)),
          ("ruit", "lines", 23, dict(flow=180, rotate=205))]),
        (5, "geel", [("ring van licht", "arcs", 0, dict(flow=190, vflip=160)), ("ventilator", "lines", 33, dict(rotate=215)),
                     ("regenbooggolf", "arcs", 24, dict(flow=180, hmove=150))],
         picture("duim omhoog"), word("HALFWEG!", "groen", 3.75),
         [("windmolen", "lines", 32, dict(rotate=215)), ("spiraal", "arcs", 19, dict(rotate=210)),
          ("scherven", "arcs", 29, dict(rotate=210))]),
        (4, "paars", [("propeller", "arcs", 37, dict(rotate=220)), ("horizon", "lines", 0, dict(flow=200, wave=165)),
                      ("puntster", "lines", 31, dict(rotate=205))],
         picture("muzieknoot"), word("DANSEN!", "paars", 3.75),
         [("tuimelvierkant", "lines", 22, dict(hflip=155, vflip=170, flow=180)), ("bloem", "arcs", 38, dict(rotate=200)),
          ("ninjaster", "lines", 27, dict(rotate=225, flow=180))]),
        (3, "cyaan", [("vijf stralen", "lines", 20, dict(rotate=215)), ("dansende ring", "arcs", 0, dict(flow=200, hflip=170, vflip=185)),
                      ("zaagblad", "arcs", 28, dict(rotate=215))],
         picture("hand omhoog"), word("JAS AAN!", "wit", 3.75),
         [("twee golven", "lines", 5, dict(flow=200, wave=160)), ("vierkante draaikolk", "lines", 47, dict(rotate=215, flow=190)),
          ("windmolen", "lines", 32, dict(rotate=230))]),
        (2, "rood", [("puntster", "lines", 30, dict(rotate=225)), ("spiraal", "arcs", 19, dict(rotate=230)),
                     ("achthoektunnel", "lines", 24, dict(zoom=170, rotate=200, flow=200))],
         picture("twee harten"), word("KUS KLAAR?", "rood", 3.75),
         [("kloppend hart", "arcs", 32, dict(zoom=155)), ("ventilator", "lines", 33, dict(rotate=240)),
          ("horizon", "lines", 0, dict(flow=220, wave=180))])]
    steps = []
    for number, color, first, image, text, last in minutes:
        steps.append(clock_step(number, number / 10, color, 7.5, minutes=True))
        steps += [show_it(name, 7.5, group, n, **ch) for name, group, n, ch in first]
        steps += [{**image, "seconden": 3.75}, text]
        steps += [show_it(name, 7.5, group, n, **ch) for name, group, n, ch in last]
    # de laatste minuut: alleen tekeningen, dus zonder donkere wissels
    for number, color in zip(range(60, 10, -5), ("cyaan", "cyaan", "blauw", "blauw", "paars", "paars", "groen", "groen", "geel", "geel")):
        steps.append(clock_step(number, number / 60, color, 5 if number > 15 else 3.5))
    steps.append({"soort": "donker", "seconden": 1.5})
    steps += digits()
    burst = [(COLORS[c], line) for c, line in rays(0, 0, 60, 300, ("rood", "geel", "groen", "cyaan", "paars", "wit"), 18)]
    steps += [{"soort": "tekening", "naam": "0:00 knal", "kanalen": {"5": 30}, "seconden": 2.5, "punten": drawing_points(burst),
               "middernacht": True},
              word("2027", "geel", 4, motion="munt"), word("GELUKKIG", "groen", 2.2), word("NIEUWJAAR", "cyaan", 2.3)]
    return steps


def long_dutch_show():
    """Met een vuurwerk als slot, voor wie er geen eigen show achter plakt."""
    presets = preset_steps()
    return [*long_dutch_steps(), *presets["Vuurpijl"], *presets["Proosten"], text_step("PROOST!", 4, "geel"),
            *presets["Feestmix snel"], text_step("2027", 8, "cyaan", motion="munt")]


def repo_steps():
    """De show uit de repo als losse stappen. De beelden zijn tekeningen, dus de tekst erin ligt vast."""
    if DATA_FILE.is_file():
        return read_json(DATA_FILE, {})["countdown"]
    from shows import nye_countdown
    cues = sorted((c for c in nye_countdown.cues() if not c.label.startswith(PERSONAL)), key=lambda c: c.at)
    steps = []
    for cue, following in zip(cues, [*cues[1:], None]):
        step = {"naam": cue.label, "seconden": round(following.at - cue.at, 2) if following else 10}
        if cue.kind == show.BLACKOUT:
            step["soort"] = "donker"
        elif cue.kind == show.FRAME:
            step.update(soort="tekening", punten=cue.points,
                        kanalen={str(i): v for i, v in enumerate(cue.cnf or []) if v})
        else:
            step.update(soort="figuren", beelden=[[s.group, s.picture, s.seconds, s.channels]
                                                  for s in cue.program_scenes])
        if cue.label.startswith("MIDNIGHT"):
            step["middernacht"] = True
        steps.append(step)
    return steps


def step_label(step):
    kind = step["soort"]
    if kind == "tekst":
        return f"Tekst: {step['tekst']} ({step['kleur']})"
    if kind == "scroll":
        return f"Scroll: {step['tekst']}"
    if kind in ("effect", "figuur"):
        names = FIGURE_NAMES.get(step["groep"], ())
        known = names[step["nummer"]] if step["nummer"] < len(names) else ""
        return f"Beeld: {known}" if known else f"{kind.capitalize()}: {step['groep']} {step['nummer']}"
    if kind == "reeks":
        return f"Reeks: {step['naam']}"
    return "Donker" if kind == "donker" else f"Beeld: {step.get('naam', 'tekening')}"


def step_cue(step, at, room=5.0):
    """Maakt van een stap een beeld. room: seconden die er zijn om het te versturen."""
    kind, label = step["soort"], step_label(step)
    if kind == "tekst":
        budget = next((n for n in range(MAX_POINTS, 16, -2) if card_need(n) <= room), 16)
        budget = max(16, min(budget, int(step.get("zuinig", budget))))     # minder punten: rustiger beeld
        points = text_points(step["tekst"], step["kleur"], step["hoogte"], budget, thin=True, coarse=step.get("grof", False))
        return show.frame(at, label, points, MOTIONS[step["beweging"]] or None)
    if kind == "tekening":
        channels = {int(k): v for k, v in step.get("kanalen", {}).items()}
        return show.frame(at, label, step["punten"], channels or None)
    if kind == "donker":
        return show.blackout(at, label)
    if kind == "reeks":
        return show.program(at, label, choreo.scenes(step["naam"]))
    if kind == "figuren":
        return show.program(at, label, [Scene(g, p, s, c) for g, p, s, c in step["beelden"]])
    if kind == "figuur":
        return show.program(at, label, Scene(FIGURES[step["groep"]], step["nummer"], 25,
                                             figure_channels(step["draaien"], step["kleurverloop"])))
    if kind == "effect":
        commands = effect_commands(FAMILIES[step["groep"]], step["nummer"], speed=step["snelheid"],
                                   sound_reactive=step["muziek"], clear_playback=False)
    elif kind == "scroll":
        commands = scroll_commands(step["tekst"], step["kleur"], step["snelheid"])
    else:
        raise ValueError(f"Onbekende soort stap: {kind}")
    return show.Cue(at, "los", label, commands=commands)


def steps_to_cues(steps, zero=None):
    """Beelden met tijden ten opzichte van zero seconden, of anders van de middernachtstap (of het begin)."""
    if not steps:
        raise ValueError("De show is nog leeg.")
    marked = next((i for i, s in enumerate(steps) if s.get("middernacht")), 0)
    at = -zero if zero is not None else -sum(s["seconden"] for s in steps[:marked])
    cues, room = [], 5.0
    for step in steps:
        cues.append(step_cue(step, at, room))
        at += step["seconden"]
        room = step["seconden"]
    return cues


def check_steps(steps):
    """Controleert een geopende show door hem helemaal op te bouwen."""
    if not isinstance(steps, list) or not steps:
        raise ValueError("dit is geen show")
    for step in steps:
        step["seconden"] = float(step["seconden"])
        if not 0.3 <= step["seconden"] <= 3600:
            raise ValueError("een stap heeft een ongeldige tijd")
    steps_to_cues(steps)
    return steps


# Persoonlijke teksten van de maker van de repo: die laten we weg.
PERSONAL = ("Chip", "MAKE SURE", "YOUR TRINKET", "ALHUMDILLAH", "NASA", "BEHIND YOU", "TIME TO HIT", "YEAH BOI",
            "CAN I GET", "MEOW", "THIS LASER SHOW", "BROUGHT TO YOU", "Claude", "& chatjippity", "(strongly",
            "& many tokens")


SHOWS = {"kort, Nederlands (vanaf 1 minuut ervoor)": dutch_steps,
         "lang, Nederlands (vanaf 10 minuten ervoor)": long_dutch_show,
         "lang, Engels, uit de repo (vanaf 10 minuten ervoor)": repo_steps}


def full_commands(cue):
    """Alles wat nodig is om dit beeld te tonen, wat er ook voor kwam."""
    if cue.kind == "los":
        return cue.commands
    if cue.kind == show.BUILTIN:
        return show.standalone(cue)
    # Eerst de tekening, dan de stand: zo zie je geen oude tekening.
    # Met beweging kiezen we de stand altijd opnieuw (snelheid 51 is niet SELECT_DRAW), anders neemt de laser die niet over.
    return [cue.commands[0], select(8, speed=51 if cue.cnf and any(cue.cnf) else 50)]


EXIT_WAYS = {1: "een keer kiezen", 2: "twee keer kiezen", 3: "twee keer kiezen met een pauze"}
exit_way = {"manier": 3}                     # wordt bij het starten ingelezen


def bridge():
    """Een cirkel in de figurenstand, om een ingebouwde animatie opnieuw te laten beginnen."""
    return [scenes_command([Scene(FIGURES["cirkels en spiralen"], 1, 25, figure_channels(0, 60))]), enter_command()]


def leave_effect(frame, way=None):
    """Opdrachten (en pauzes in seconden) om van iets bewegends bij een tekening te komen.

    Met een webcam nagegaan op type 1: eerst de tekenstand kiezen en dan pas de tekening sturen.
    Andersom negeert de laser de tekenstand en blijft het figuur staan.
    """
    way = way or exit_way["manier"]
    return {1: [SELECT_DRAW, frame], 2: [SELECT_DRAW, SELECT_DRAW, frame], 3: [SELECT_DRAW, 0.5, SELECT_DRAW, frame]}[way]


def leave_extra(frame):
    """Hoeveel seconden dat langer duurt dan alleen de tekening en de stand."""
    steps = leave_effect(frame)
    return (show.cue_seconds([s for s in steps if isinstance(s, str)]) + sum(s for s in steps if not isinstance(s, str))
            - show.cue_seconds([frame, SELECT_DRAW]))


def dark_command():
    """Een lege tekening: anders flitst de vorige tekst op als de laser weer naar de tekenstand gaat."""
    dark = show.blackout(0, "donker")
    show.encode(dark)
    return dark.commands[0]


def prepare_cues(cues, first=None):
    """Maakt een show geschikt voor type 1: tussen figuur en tekening moet de laser van stand wisselen.

    Kost dat op een plek te veel tijd, dan vervalt een figuur; cijfers en teksten gaan voor.
    """
    done = []
    for cue in sorted((c for c in cues if first is None or c.at >= first), key=lambda c: c.at):
        figure = cue.kind in (show.BUILTIN, "los")
        if not figure:
            show.encode(cue)
        while True:
            same = bool(done) and cue.kind != "los" and done[-1].kind != "los" and (
                (done[-1].kind == show.BUILTIN) == figure)
            # Bij figuren sturen we de figurenstand altijd mee: type 1 wisselt anders misschien niet.
            cue.commands = cue.commands[:1] if same and not figure else full_commands(cue)
            cue.hold = show.cue_seconds(cue.commands) - show.command_seconds(cue.commands[0]) if same and figure else 0
            cue.send_start = cue.at + cue.hold - cue.seconds
            if done and not figure and done[-1].kind in (show.BUILTIN, "los"):
                cue.send_start -= max(0, leave_extra(cue.commands[0]))
            if done and figure and done[-1].kind == show.FRAME:
                cue.send_start -= show.command_seconds(dark_command()) + show.COMMAND_GAP_SECONDS
            short = show.COMMAND_GAP_SECONDS + show.MIN_SLACK_SECONDS - (
                cue.send_start - done[-1].at - done[-1].hold) if done else 0
            if short <= 0:
                done.append(cue)
                break
            if figure and done[-1].kind == show.FRAME:
                cue.short = short, "ervoor"             # het beeld ervoor duurt te kort
                break
            done.pop().short = short, "zelf"            # dit beeld duurt zelf te kort voor het volgende
    return done


def party_look(previous):
    name = random.choice([n for n in choreo.SEQUENCES if n not in STROBES and n != previous])
    return name, [scenes_command(choreo.scenes(name)), enter_command()]


# ---------------------------------------------------------------- bewegende figuren

WHITE, RED, VIOLET, BLUE, GREEN, OWN = 0, 16, 32, 48, 64, 80


def moving(name, *scenes, up=False):
    """Een beeld dat de laser zelf laat bewegen. scenes: (groep, figuur, seconden, kanalen)."""
    step = {"soort": "figuren", "naam": name, "seconden": 10,
            "beelden": [[group, picture, seconds, channels] for group, picture, seconds, channels in scenes]}
    if up:
        step["boven"] = True
    return step


def feast_steps():
    def one(name, group, picture, **channels):
        return moving(name, (group, picture, 25, {"color": OWN, **channels}))

    def two(name, group, first, second, **channels):
        return moving(name, *[(group, p, 6, {"color": OWN, **channels}) for p in (first, second)])
    real = [
        moving("dust devil", ("arcs", 34, 8, {"rotate": 220, "hmove": 140, "color": WHITE}),
               ("arcs", 34, 6, {"rotate": 250, "hmove": 170, "color": WHITE, "wave": 135})),
        one("paarse wervelwind", "arcs", 34, color=VIOLET, rotate=235, hmove=150),
        one("kloppend hart", "arcs", 32, zoom=150), one("draaiend hart", "arcs", 32, vflip=155),
        one("zonnester", "arcs", 31, rotate=200, flow=170), one("knipperbloem", "arcs", 36, zoom=150, rotate=170),
        one("propeller", "arcs", 37, rotate=235), one("bloemblad", "arcs", 38, rotate=190, flow=180),
        one("tuimelbloem", "arcs", 38, hflip=150, vflip=140), one("bloemenmolen", "arcs", 33, rotate=210),
        one("zaagblad", "arcs", 28, rotate=230), one("scherven", "arcs", 29, rotate=220),
        one("acht cirkels", "arcs", 30, rotate=205), one("dansende cirkels", "arcs", 8, rotate=200, vflip=150),
        one("sterschild", "arcs", 43, vflip=160), one("muziekmunt", "arcs", 35, vflip=160),
        one("bogen", "arcs", 39, hflip=150, flow=160), one("drie spiralen", "arcs", 21, rotate=205),
        one("stralen", "lines", 20, rotate=200), one("snelle stralen", "lines", 20, rotate=248, flow=200),
        one("ventilator", "lines", 33, rotate=235), one("windmolen", "lines", 32, rotate=210),
        one("grote windmolen", "lines", 28, rotate=190, vflip=140), one("ninjaster", "lines", 27, rotate=240),
        one("ninjaster op reis", "lines", 27, rotate=230, hmove=150, vmove=190),
        one("twaalfpuntster", "lines", 31, rotate=195, flow=170), one("pentagram", "lines", 29, rotate=200, flow=160),
        one("tuimelvierkant", "lines", 22, hflip=150, vflip=165), one("draaiend vierkant", "lines", 22, rotate=205, flow=170),
        one("achthoektunnel", "lines", 24, rotate=180, zoom=150), one("losse balken", "lines", 34, rotate=220),
        one("zandloper", "lines", 36, rotate=190), one("vier blokjes", "lines", 37, rotate=215, flow=160),
        one("kruislicht", "lines", 19, rotate=205), one("vierkante draaikolk", "lines", 47, rotate=215),
        one("tuimelende driehoek", "lines", 21, hflip=150, vflip=165)]
    return real + [moving("zwaaiende straal", ("arcs", 41, 8, {"rotate": 220, "hmove": 140, "color": WHITE}),
                   ("arcs", 41, 6, {"rotate": 250, "hmove": 170, "color": WHITE, "wave": 135})),
            one("paarse zwaaistraal", "arcs", 41, color=VIOLET, rotate=235, hmove=150),
            one("rode zwaaistraal", "arcs", 41, color=RED, rotate=200, vmove=145, wave=140),
            one("tollend hart", "arcs", 32, rotate=215), one("wild golvend hart", "arcs", 32, rotate=245, wave=140),
            one("spiraal", "arcs", 19, rotate=200), one("zwevende spiraal", "arcs", 19, rotate=180, hmove=150, vmove=170),
            one("kantelende spiraal", "arcs", 19, hflip=150, vflip=165),
            one("regenboogring", "arcs", 0, flow=200), one("dansende ring", "arcs", 0, hflip=150, vflip=170, flow=170),
            one("vliegende ring", "arcs", 0, hmove=150, vmove=215, size=90, flow=180),
            one("golvende propeller", "arcs", 37, wave=150, rotate=170), one("snelle bloemenmolen", "arcs", 33, rotate=230),
            one("tornado", "arcs", 34, rotate=220), one("tornado op reis", "arcs", 34, rotate=190, hmove=150, size=60),
            one("tollende bloem", "arcs", 36, rotate=200, flow=170), one("kloppend bloempje", "arcs", 44, zoom=150, rotate=170),
            one("snel bloempje", "arcs", 45, rotate=235), one("tollend bloempje", "arcs", 46, rotate=190, flow=180),
            one("tuimelend bloempje", "arcs", 46, hflip=150, vflip=140), one("tollende boog", "arcs", 40, rotate=210),
            one("tollende muzieknoot", "arcs", 35, rotate=205), one("dansende ringenboog", "arcs", 9, rotate=200, vflip=150),
            one("draaiende zonnester", "arcs", 31, vflip=160), one("draaiende stippenring", "arcs", 42, vflip=160),
            one("kloppende sikkels", "arcs", 39, zoom=150), one("draaiende sikkels", "arcs", 39, vflip=155),
            one("tollend sterschild", "arcs", 43, rotate=215), one("kleurig bloempje", "arcs", 47, hflip=150, flow=160),
            one("tollende balk", "lines", 39, rotate=200), one("snelle balk", "lines", 39, rotate=248, flow=200),
            one("tuimelende balk", "lines", 39, hflip=145, vflip=165),
            one("dikke tollende balk", "lines", 25, rotate=215), one("tollende V-trap", "lines", 41, rotate=235),
            one("tollend trapje", "lines", 40, rotate=210), one("drie blokken op reis", "lines", 35, rotate=190, vflip=140),
            one("snelle ventilator", "lines", 33, rotate=240), one("ventilator op reis", "lines", 33, rotate=230, hmove=150, vmove=190),
            one("tollende rij blokjes", "lines", 38, rotate=195, flow=170), one("tuimelende ninjaster", "lines", 27, hflip=150, vflip=165),
            one("molen met vijf wieken", "lines", 28, rotate=205, flow=170), one("kloppende puntster", "lines", 30, rotate=180, zoom=150),
            one("tollend blokje", "lines", 42, rotate=220), one("tollende grote zigzag", "lines", 45, rotate=190),
            one("tollende zigzag", "lines", 46, rotate=215, flow=160), one("tollende ruit", "lines", 23, rotate=205),
            two("bloem en bloempje", "arcs", 36, 46, rotate=205), two("trapje en blokjes", "lines", 40, 38, rotate=215),
            two("ring en spiraal", "arcs", 0, 19, rotate=190, hmove=150),
            one("danser", "animation_b", 11), one("spinnenweb", "animation_a", 46),
            sequence_step("serpent", 14), sequence_step("liquid_sky", 19), sequence_step("stampede", 19),
            sequence_step("flock", 22), sequence_step("night_hunt", 23)]


def disco_moving():
    """Vlakken en golven die bewegen zonder te draaien, voor boven de hoofden."""
    def one(name, group, picture, **channels):
        return moving(name, (group, picture, 25, {"color": OWN, **channels}), up=True)
    return [one("golvend vlak", "lines", 14, color=GREEN, wave=140), one("golvend vlak snel", "lines", 14, color=BLUE, wave=190),
            one("rode golf", "lines", 14, color=RED, wave=165), one("stromende kleuren", "lines", 14, flow=190, color=112),
            one("golf van kleuren", "lines", 0, flow=180, wave=150), one("zwevend vlak", "lines", 14, color=VIOLET, hmove=150),
            one("slang", "arcs", 24, color=GREEN, hmove=150, wave=140), one("snelle slang", "arcs", 24, hmove=195, wave=170),
            one("rustige slang", "arcs", 25, hmove=140), one("dansende golf", "arcs", 24, flow=190, wave=155),
            one("lopende strepen", "lines", 11, hmove=160), one("parelsnoer", "arcs", 7, hmove=150),
            one("golvende parels", "arcs", 7, wave=150, flow=160), one("rij spiralen", "arcs", 22, hmove=145, flow=170),
            one("tralies", "lines", 15, hmove=150), one("golvende tralies", "lines", 15, wave=150, flow=170),
            one("blokjestrein", "lines", 38, hmove=175)]


# Icoontjes uit de repo (shows/icons.py): naam daar -> (naam hier, hoofdkleur, tweede kleur)
REPO_ICONS = {
    "laugh": ("schater", "geel", "rood"), "shock": ("schrik", "geel", "cyaan"), "calm": ("rustig gezicht", "geel", "cyaan"),
    "dizzy": ("duizelig", "geel", "paars"), "lips": ("lippen", "rood", "wit"), "mask": ("masker", "paars", "geel"),
    "sunglasses": ("zonnebril", "blauw", "wit"), "crown": ("kroon", "geel", "rood"), "gem": ("diamant", "cyaan", "wit"),
    "heart_arrow": ("hart met pijl", "rood", "geel"), "cherry_heart": ("kersenhart", "rood", "groen"),
    "heart_in_hands": ("hart in handen", "geel", "rood"), "champagne": ("champagne", "geel", "groen"),
    "cocktail": ("cocktail", "cyaan", "rood"), "pint": ("glas bier", "geel", "wit"), "exposure_coupe": ("coupe", "cyaan", "geel"),
    "confetti": ("confetti", "geel", "paars"), "balloon": ("ballon", "rood", "wit"), "survey_balloon": ("luchtballon", "rood", "geel"),
    "gift_box": ("doos met strik", "paars", "geel"), "candle": ("kaars", "wit", "geel"), "torch": ("fakkel", "geel", "rood"),
    "flame": ("vlam", "rood", "geel"), "bonfire": ("kampvuur", "geel", "rood"), "chili": ("peper", "rood", "groen"),
    "pastry": ("gebakje", "geel", "paars"), "dinner_plate": ("bord met bestek", "wit", "cyaan"), "ice_cube": ("ijsblokje", "cyaan", "wit"),
    "mirror_ball": ("discobal", "cyaan", "wit"), "dancefloor": ("dansvloer", "paars", "cyaan"), "samba_dancer": ("sambadanser", "groen", "geel"),
    "ballerina": ("ballerina", "paars", "wit"), "voguer": ("poserende danser", "cyaan", "paars"), "singer": ("zanger", "geel", "cyaan"),
    "microphone": ("microfoon", "wit", "cyaan"), "headphones": ("koptelefoon", "paars", "cyaan"), "record": ("plaat", "wit", "rood"),
    "decks": ("draaitafels", "cyaan", "rood"), "sound_system": ("geluidsinstallatie", "blauw", "cyaan"), "drum_kit": ("drumstel", "rood", "wit"),
    "hand_drum": ("trommel", "geel", "rood"), "drumsticks": ("drumstokken", "geel", "wit"), "megaphone": ("megafoon", "rood", "wit"),
    "flip_cassette": ("cassettebandje", "paars", "wit"), "crowd": ("publiek", "blauw", "cyaan"), "embrace": ("omhelzing", "rood", "cyaan"),
    "handshake": ("handdruk", "geel", "cyaan"), "praying": ("gevouwen handen", "geel", "wit"), "peace_sign": ("vredesteken", "groen", "wit"),
    "hand": ("hand", "geel", "wit"), "warning": ("waarschuwing", "geel", "rood"), "no_smoking": ("niet roken", "rood", "wit"),
    "clover": ("klavertje", "groen", "wit"), "dice": ("dobbelsteen", "wit", "rood"), "gamepad": ("spelcomputer", "paars", "groen"),
    "dartboard": ("dartbord", "rood", "groen"), "football": ("voetbal", "wit", "cyaan"), "basketball": ("basketbal", "geel", "rood"),
    "baseball": ("honkbal", "wit", "rood"), "boxing_ring": ("boksring", "rood", "wit"), "bicycle": ("fiets", "groen", "wit"),
    "race_car": ("raceauto", "rood", "wit"), "car_front": ("auto", "blauw", "geel"), "lowrider": ("lage auto", "paars", "geel"),
    "airliner": ("vliegtuig", "wit", "cyaan"), "paper_plane": ("papieren vliegtuig", "wit", "cyaan"), "cruise_ship": ("cruiseschip", "wit", "blauw"),
    "steam_locomotive": ("stoomtrein", "groen", "rood"), "road": ("weg", "wit", "geel"), "anchor": ("anker", "blauw", "wit"),
    "surfer": ("surfer", "geel", "cyaan"), "swimmer": ("zwemmer", "geel", "cyaan"), "runner": ("hardloper", "groen", "wit"),
    "globe": ("wereldbol", "blauw", "groen"), "eiffel_tower": ("eiffeltoren", "geel", "wit"), "clock_tower": ("klokkentoren", "geel", "wit"),
    "temple": ("tempel", "wit", "geel"), "fairy_castle": ("sprookjeskasteel", "paars", "geel"), "house": ("huis", "geel", "rood"),
    "door": ("deur", "geel", "wit"), "bed": ("bed", "blauw", "wit"), "snooze": ("slapen", "blauw", "wit"),
    "moon": ("maan", "geel", "wit"), "cloud": ("wolk", "wit", "blauw"), "storm_cloud": ("onweerswolk", "blauw", "geel"),
    "shooting_star": ("vallende ster", "geel", "wit"), "sunset": ("zonsondergang", "geel", "rood"), "snowflake": ("sneeuwkristal", "cyaan", "wit"),
    "palm": ("palmboom", "groen", "geel"), "leaf": ("blad", "groen", "wit"), "sprout": ("kiemplantje", "groen", "geel"),
    "flamingo": ("flamingo", "paars", "wit"), "toucan": ("toekan", "groen", "geel"), "lion": ("leeuw", "geel", "rood"),
    "bat_flight": ("vleermuis", "paars", "wit"), "ghost": ("spook", "wit", "cyaan"), "skeleton": ("skelet", "wit", "rood"),
    "headstone": ("grafsteen", "wit", "groen"), "spider_web": ("spinnenweb", "wit", "paars"), "wings": ("vleugels", "wit", "cyaan"),
    "caped_hero": ("superheld", "rood", "blauw"), "greek_helmet": ("helm", "geel", "rood"), "shield": ("schild", "blauw", "geel"),
    "key": ("sleutel", "geel", "wit"), "padlock": ("hangslot", "geel", "wit"), "magnifier": ("vergrootglas", "cyaan", "wit"),
    "lightbulb": ("lamp", "geel", "wit"), "battery": ("batterij", "groen", "wit"), "smartphone": ("telefoon", "cyaan", "wit"),
    "telephone": ("oude telefoon", "rood", "wit"), "television": ("televisie", "blauw", "wit"), "turbine": ("windturbine", "wit", "cyaan"),
    "atom": ("atoom", "cyaan", "rood"), "infinity": ("oneindig", "paars", "cyaan"), "hourglass": ("zandloper", "geel", "wit"),
    "alarm_clock": ("wekker", "rood", "wit"), "wristwatch": ("horloge", "wit", "geel"), "stopwatch": ("stopwatch", "wit", "rood"),
    "cash": ("geld", "groen", "wit"), "coin": ("munt", "geel", "wit"), "gold_bar": ("goudstaaf", "geel", "wit"),
    "envelope": ("envelop", "wit", "rood"), "open_book": ("boek", "wit", "cyaan"), "mortarboard": ("afstudeerhoed", "blauw", "geel"),
    "fashion_camera": ("camera", "wit", "cyaan"), "shirt": ("shirt", "cyaan", "wit"), "handbag": ("handtas", "paars", "geel"),
    "suitcase": ("koffer", "geel", "wit"), "parent_and_child": ("ouder en kind", "groen", "geel"), "jigsaw_heart": ("puzzelhart", "rood", "paars"),
    "eclipse": ("zonsverduistering", "geel", "wit"), "teardrop": ("druppel", "blauw", "wit"), "trampoline": ("trampoline", "blauw", "geel"),
    "theatre_marquee": ("theaterbord", "geel", "rood"), "peek": ("gluren", "geel", "wit"), "arrow": ("pijl", "groen", "wit")}
ENGLISH = {"red": "rood", "green": "groen", "blue": "blauw", "yellow": "geel", "cyan": "cyaan", "purple": "paars", "white": "wit"}


def fit_points(points, half=300):
    """In het midden en op maat, zodat elk plaatje even groot begint."""
    xs, ys = [p[0] for p in points], [p[1] for p in points]
    middle = (min(xs) + max(xs)) / 2, (min(ys) + max(ys)) / 2
    scale = half / (max(max(xs) - min(xs), max(ys) - min(ys)) / 2 or 1)
    return [[round((p[0] - middle[0]) * scale), round((p[1] - middle[1]) * scale), p[2], p[3]] for p in points]


def repo_icon_steps():
    if DATA_FILE.is_file():
        return read_json(DATA_FILE, {})["icons"]
    to_english = {dutch: english for english, dutch in ENGLISH.items()}
    result = []
    for key, (name, main_color, accent) in REPO_ICONS.items():
        if key in icons.ICONS:
            points = icons.icon(key, 0, (to_english[main_color], to_english[accent]), 250)
            result.append({"soort": "tekening", "naam": name, "punten": fit_points(points), "kanalen": {}, "seconden": 5})
    return result


def library_steps():
    """Losse beelden uit de bibliotheek van de repo die geen eigen naam of muziek nodig hebben."""
    if DATA_FILE.is_file():
        return read_json(DATA_FILE, {})["library"]
    from shows import library
    catalogue = read_json(ROOT / "docs" / "library" / "library.json", [])
    result, seen = [], set()
    for entry in catalogue:
        name = entry["id"].partition(":")[2]
        if entry["kind"] not in ("geo", "haze", "nye", "safari") or name in seen or name == "eyes_close":
            continue
        seen.add(name)
        cue = library.get(entry["id"]).cues(at=0)[0]
        if cue.kind == show.FRAME and len(cue.points) > 1:
            result.append({"soort": "tekening", "naam": name.replace("_", " "), "punten": [list(p) for p in cue.points],
                           "kanalen": {str(i): v for i, v in enumerate(cue.cnf or []) if v}, "seconden": 8})
    return result


def countdown_steps():
    """Elk beeld uit de Engelse aftelshow een keer: eerst de figuren, dan de tekeningen en teksten."""
    seen, figures, frames = set(), [], []
    for step in repo_steps():
        content = json.dumps([step.get("punten"), step.get("beelden"), step.get("kanalen")])
        if step["soort"] == "donker" or content in seen:
            continue
        seen.add(content)
        step.pop("middernacht", None)
        step["seconden"] = max(3, min(10, step["seconden"]))
        (figures if step["soort"] == "figuren" else frames).append(step)
    return figures + frames


def with_speed(value, speed):
    """Schaalt een bewegingskanaal: 128 is stil tot 255 het snelst; lagere waarden zijn vaste standen."""
    return value if value < 128 else max(130, min(254, round(128 + (value - 128) * speed / 70)))


# ---------------------------------------------------------------- live raster

# Kleurkanaal van de ingebouwde figuren; geel en cyaan bestaan daar niet als vaste kleur.
FIGURE_COLORS = {"wit": 0, "rood": 16, "paars": 32, "blauw": 48, "groen": 64}
EFFECT_COLORS = {"rood": "red", "groen": "green", "blauw": "blue", "geel": "yellow", "cyaan": "cyan",
                 "paars": "purple", "wit": "white"}
FIGURE_MOTIONS = {"draaien": {"rotate": 150}, "munt": {"vflip": 150}, "kantelen": {"hflip": 150},
                  "zoomen": {"zoom": 150}, "golven": {"wave": 150}}
MORE_ICONS = {"luidspreker": ("speaker", "cyaan", "geel"), "stel": ("couple", "rood", "cyaan"),
              "mensen": ("people", "groen", "geel"), "handen": ("hands", "geel", "wit"),
              "oog": ("eye", "cyaan", "blauw"), "vraagteken": ("question", "paars", "wit"),
              "uitroepteken": ("exclaim", "rood", "wit"), "metronoom": ("metronome", "wit", "rood"),
              "glitters": ("sparkles", "geel", "wit"), "vogels": ("birds", "cyaan", "wit"),
              "golf": ("wave", "blauw", "cyaan"), "spiraal": ("spiral", "groen", "paars")}


def icon_step(name, shapes):
    strokes = [(COLORS[color], [(x * 2.6, y * 2.6) for x, y in points]) for color, points in shapes]
    return {"soort": "tekening", "naam": name, "punten": drawing_points(strokes), "kanalen": {}, "seconden": 5}


def figure_step(group, number):
    return {"soort": "figuur", "groep": group, "nummer": number, "draaien": 0, "kleurverloop": 0, "seconden": 8}


def effect_step(group, number):
    return {"soort": "effect", "groep": group, "nummer": number, "snelheid": 70, "muziek": False, "seconden": 8}


def disco_steps():
    """Vlakken van licht voor boven de hoofden: alles staat in de bovenste helft van het beeld."""
    def wave(y, height, length, phase=0):
        return [(x, y + height * math.sin(x / length + phase)) for x in range(-330, 331, 15)]

    def flat(y):
        return [(x, y) for x in range(-330, 331, 60)]

    def step(name, shapes, **channels):
        return {"soort": "tekening", "naam": name, "kanalen": {k[1:]: v for k, v in channels.items()}, "seconden": 8,
                "boven": True, "punten": drawing_points([(COLORS[c], p) for c, p in shapes])}
    # Beide uiteinden iets anders, zodat vereenvoudigen de punten van een rechte lijn niet weghaalt.
    return [step("lijn", [("groen", flat(170))]),
            step("golf", [("groen", wave(170, 60, 70))]),
            step("dubbele golf", [("blauw", wave(230, 40, 70)), ("cyaan", wave(110, 40, 70, 3.1))], k11=100),
            step("gekruiste golf", [("rood", wave(170, 60, 80)), ("blauw", wave(170, 60, 80, 3.14))], k11=90),
            step("drie golven", [(c, wave(y, 25, 60)) for c, y in (("rood", 260), ("groen", 170), ("blauw", 80))],
                 k11=100),
            step("twee lijnen", [("cyaan", flat(230)), ("paars", flat(110))]),
            step("drie lijnen", [("rood", flat(270)), ("groen", flat(180)), ("blauw", flat(90))]),
            step("onderbroken lijn", [("groen", [(x, 170), (x + 60, 170)]) for x in range(-330, 300, 110)]),
            step("zaagtand", [("geel", [(-320 + 80 * i, 220 if i % 2 else 120) for i in range(9)])], k11=90),
            step("waaier omhoog", [(c, [(0, 30), (x, 320)]) for c, x in zip(
                ("rood", "geel", "groen", "cyaan", "blauw", "paars"), (-300, -180, -60, 60, 180, 300))]),
            step("tunnel boven", [("paars", arc(0, 175, 140, 140, 0, 360, 36))]),
            step("vingers", [("groen", [(0, 20), (x, 320)]) for x in range(-160, 161, 40)]),
            step("brede vingers", [("paars", [(0, 20), (x, 320)]) for x in range(-320, 321, 80)]),
            step("dubbele waaier", [("cyaan", [(s * 200, 20), (s * 200 + x, 320)]) for s in (-1, 1)
                                    for x in (-110, -55, 0, 55, 110)]),
            step("kruisende beams", [(c, p) for c, p in (("paars", [(-320, 80), (320, 260)]),
                                                         ("cyaan", [(-320, 260), (320, 80)]))]),
            step("zoeklichten", [("wit", [(-250, 20), (-120, 320)]), ("wit", [(250, 20), (120, 320)])]),
            step("lichtpoort", [("blauw", [(-260, 20), (-260, 300), (260, 300), (260, 20)])]),
            step("dubbele helix", [("cyaan", wave(170, 60, 50)), ("paars", wave(170, 60, 50, math.pi))]),
            step("schuin vlak", [("cyaan", [(-330, 100), (330, 240)])]),
            step("ladder", [("geel", [(-60 - i * 40, 60 + i * 60), (60 + i * 40, 60 + i * 60)]) for i in range(5)])]


def pattern_steps():
    """Geometrische patronen, berekend met formules. Een kleurlijst verdeelt de lijn in stukken."""
    turn = 2 * math.pi

    def curve(name, colors, function, count=150, **channels):
        points = [function(turn * i / count) for i in range(count + 1)]
        biggest = max(max(abs(x), abs(y)) for x, y in points) or 1
        points = [(x * 300 / biggest, y * 300 / biggest) for x, y in points]
        size = math.ceil(count / len(colors))
        strokes = [(COLORS[c], points[i * size:(i + 1) * size + 1]) for i, c in enumerate(colors)]
        return finish(name, strokes, channels)

    def finish(name, strokes, channels):
        return {"soort": "tekening", "naam": name, "kanalen": {k[1:]: v for k, v in channels.items()}, "seconden": 8,
                "punten": drawing_points(strokes)}

    def polar(radius):
        return lambda t: (radius(t) * math.cos(t), radius(t) * math.sin(t))

    def lissajous(a, b, phase):
        return lambda t: (math.sin(a * t + phase), math.sin(b * t))

    def spiro(big, small, pen):
        return lambda t: ((big - small) * math.cos(t * small) + pen * math.cos((big - small) * t),
                          (big - small) * math.sin(t * small) - pen * math.sin((big - small) * t))

    def nested(name, sides, count, colors, twist=0, **channels):
        return finish(name, [(COLORS[colors[i % len(colors)]],
                              polygon(sides, 90 + twist * i, 300 * (count - i) / count)) for i in range(count)], channels)

    def around(name, colors, count, line, **channels):
        strokes = []
        for i in range(count):
            a = turn * i / count
            strokes.append((COLORS[colors[i % len(colors)]],
                            [(x * math.cos(a) - y * math.sin(a), x * math.sin(a) + y * math.cos(a)) for x, y in line]))
        return finish(name, strokes, channels)
    rainbow = ("rood", "geel", "groen", "cyaan", "blauw", "paars")
    return [curve("roos 3", ("paars",), polar(lambda t: math.cos(3 * t)), 90),
            curve("roos 5", ("rood", "geel"), polar(lambda t: math.cos(5 * t)), 120, k6=145),
            curve("roos 4", ("cyaan", "blauw"), polar(lambda t: math.cos(2 * t)), 110, k6=210),
            curve("bloem 6", ("paars", "cyaan"), polar(lambda t: 1 + 0.45 * math.cos(6 * t)), 140, k6=145),
            curve("bloem 8", rainbow, polar(lambda t: 1 + 0.3 * math.cos(8 * t)), 144, k6=145),
            curve("zeester", ("geel",), polar(lambda t: 1 + 0.6 * math.cos(5 * t)), 120, k6=140),
            curve("lus 1:2", ("groen",), lissajous(1, 2, 0), 80),
            curve("lus 2:3", ("cyaan", "groen"), lissajous(2, 3, 0.6), 130, k8=150),
            curve("lus 3:4", ("rood", "paars", "blauw"), lissajous(3, 4, 0.4), 150),
            curve("lus 3:5", ("blauw", "cyaan"), lissajous(3, 5, 0.5), 150, k8=145),
            curve("spirograaf 5", ("paars", "rood"), spiro(5, 2, 2.4), 150, k6=140),
            curve("spirograaf 7", ("cyaan", "groen"), spiro(7, 3, 3.2), 152, k6=210),
            curve("spirograaf 8", rainbow, spiro(8, 3, 2.6), 150),
            curve("spiraal", ("groen", "cyaan", "blauw"), lambda t: (t * math.cos(4 * t), t * math.sin(4 * t)), 140, k6=170),
            curve("kleine spiraal", ("paars",), lambda t: (t * math.cos(2 * t), t * math.sin(2 * t)), 80, k6=230),
            curve("vlinder", ("paars", "rood", "geel"), lambda t: (
                math.sin(t) * (math.exp(math.cos(t)) - 2 * math.cos(4 * t)),
                math.cos(t) * (math.exp(math.cos(t)) - 2 * math.cos(4 * t))), 150, k8=140),
            curve("vier punten", ("cyaan",), lambda t: (math.cos(t) ** 3, math.sin(t) ** 3), 80, k6=145),
            curve("strik", ("rood", "geel"), lambda t: (math.cos(t), math.sin(t) * math.cos(t)), 80, k7=145),
            nested("vierkanten in elkaar", 4, 6, ("paars", "blauw"), 12, k6=140),
            nested("driehoeken in elkaar", 3, 6, ("geel", "rood"), 15, k6=210),
            nested("zeshoektunnel", 6, 5, ("groen", "cyaan"), 0, k5=110),
            nested("vijfhoektunnel", 5, 5, rainbow, 10, k5=110),
            nested("regenboogtunnel", 12, 6, rainbow, 0, k5=30),
            around("zon", ("geel", "rood"), 16, [(120, 0), (300, 0)], k6=145),
            around("dubbele zon", rainbow, 24, [(150, 0), (300, 0)], k6=210),
            around("windmolen", rainbow, 6, [(0, 0), (300, 0), (190, 110), (0, 0)], k6=150),
            around("molen met bogen", ("cyaan", "paars"), 6, [(0, 0), (110, 20), (210, 80), (280, 180)], k6=220),
            around("sterrenkrans", ("wit", "geel"), 6, [(p[0] * 0.7 + 200, p[1] * 0.7) for p in star(0, 0, 98, 40)], k6=140),
            around("ringenkrans", rainbow, 6, arc(170, 0, 110, 110, 0, 360, 22), k6=145),
            around("ovalenkruis", ("rood", "groen", "blauw"), 3, arc(0, 0, 300, 90, 0, 360, 36), k6=140),
            around("blokkenkrans", ("groen", "geel"), 8, [(180, -35), (250, -35), (250, 35), (180, 35), (180, -35)], k6=215),
            around("zigzagring", ("paars",), 12, [(200, 0), (300 * math.cos(turn / 24), 300 * math.sin(turn / 24)),
                                                  (200 * math.cos(turn / 12), 200 * math.sin(turn / 12))], k6=145)]


def rainbow_steps():
    """Echte regenbogen: zes bogen, om en om getekend zodat de laser weinig hoeft te springen."""
    order = ("rood", "geel", "groen", "cyaan", "blauw", "paars")

    def bow(size=300, y=-140, gap=30):
        return [(COLORS[c], arc(0, y, size - gap * i, size - gap * i, *((180, 0) if i % 2 == 0 else (0, 180)), 12))
                for i, c in enumerate(order)]

    def cloud(x, y):
        line = [*arc(x - 45, y, 32, 32, 200, 80, 4), *arc(x, y + 22, 42, 42, 150, 30, 5), *arc(x + 45, y, 32, 32, 100, -20, 4)]
        return COLORS["wit"], [*line, line[0]]

    def step(name, strokes, **channels):
        return {"soort": "tekening", "naam": name, "kanalen": {k[1:]: v for k, v in channels.items()}, "seconden": 4,
                "punten": drawing_points(strokes)}
    clouds = [*bow(270, -90, 24), cloud(-200, -130), cloud(200, -130)]
    under = [(c, [(x, y - 150) for x, y in s]) for c, s in points_to_strokes(text_points("RAINBOW", "wit", 110, thin=True))]
    ready = [step("regenboog", bow()), step("groeiende regenboog", bow(), k5=30),
             step("kloppende regenboog", bow(), k5=110), step("golvende regenboog", bow(), k11=120),
             step("regenboog met wolken", clouds), step("groeiende regenboog met wolken", clouds, k5=30),
             step("regenboog met tekst", [*bow(270, -70, 26), *under])]
    ring = [s for s in feast_steps() if s["naam"] == "regenboogring"]
    return ready + ring + [s for s in pattern_steps() if s["naam"] == "regenboogtunnel"]


# Emoji uit Lucide: naam -> (naam daar, kleur per lijn; de laatste kleur geldt ook voor de rest).
LUCIDE_EMOJI = {
    "duim omhoog": ("thumbs-up", "yc"), "duim omlaag": ("thumbs-down", "yc"), "hand omhoog": ("hand", "y"),
    "rockhand": ("hand-metal", "y"), "hart in de hand": ("hand-heart", "yryy"), "spierballen": ("biceps-flexed", "y"),
    "handdruk": ("handshake", "yycc"), "wijzende vinger": ("pointer", "y"),
    "gebroken hart": ("heart-crack", "wr"), "glinstering": ("sparkles", "ywwc"), "vlam": ("flame", "r"),
    "kroon": ("crown", "yp"), "diamant": ("gem", "bcw"), "feestknaller": ("party-popper", "rgcpbprccy"),
    "ballon": ("balloon", "wwr"), "beker": ("trophy", "yywcyy"), "medaille": ("medal", "rrrcyw"),
    "raket": ("rocket", "rycr"), "bom": ("bomb", "wyr"), "wekker": ("alarm-clock", "ryccww"),
    "bier": ("beer", "yyywy"), "wijn": ("wine", "wrww"), "cocktail": ("martini", "cgg"), "koffie": ("coffee", "wwyw"),
    "frisdrank": ("cup-soda", "rwcr"), "pizza": ("pizza", "rgrry"), "hamburger": ("hamburger", "ryyg"),
    "popcorn": ("popcorn", "yrrr"), "donut": ("donut", "py"), "ijsje": ("ice-cream-cone", "ypp"),
    "gebakken ei": ("egg-fried", "yw"), "kippenpoot": ("drumstick", "yw"), "snoepje": ("candy", "wwpcp"),
    "lolly": ("lollipop", "pwc"), "banaan": ("banana", "y"), "appel": ("apple", "gr"), "wortel": ("carrot", "rgr"),
    "kat": ("cat", "yggr"), "hond": ("dog", "rwycy"), "konijn": ("rabbit", "wcwwp"), "beer": ("panda", "rw"),
    "vis": ("fish", "cwcbbb"), "vogel": ("bird", "wcyyyr"), "schildpad": ("turtle", "ggyg"), "slak": ("snail", "ryccc"),
    "eekhoorn": ("squirrel", "ryyr"), "pootafdruk": ("paw-print", "pppw"), "spook": ("ghost", "ccw"), "robot": ("bot", "rcwwgg"),
    "roos": ("rose", "rrggr"), "klavertje vier": ("clover", "gg"), "palmboom": ("tree-palm", "gggy"), "maan": ("moon", "y"),
    "paraplu": ("umbrella", "wyp"), "auto": ("car", "rwrw"), "vliegtuig": ("plane", "c"), "gitaar": ("guitar", "wywr"),
    "microfoon": ("mic", "wcw"), "spelcomputer": ("gamepad-2", "wwrgb"), "dobbelstenen": ("dices", "ryyrcc"),
    "volleybal": ("volleyball", "ybrbyw"), "camera": ("camera", "wc"), "gloeilamp": ("lightbulb", "yww"),
    "toneelmaskers": ("drama", "cycccccp"),
}


def emoji_steps():
    """Gezichtjes uit losse ogen, monden en extra's, en gekleurde voorwerpen uit Lucide."""
    dots = [left_eye(), right_eye()]
    happy = [("cyaan", arc(s * 35, 18, 16, 18, 180, 0, 6)) for s in (-1, 1)]
    closed = [("cyaan", arc(s * 35, 32, 16, 14, 180, 360, 6)) for s in (-1, 1)]
    crosses = [("cyaan", [(s * 35 + a * 14, 42), (s * 35 - a * 14, 14)]) for s in (-1, 1) for a in (-1, 1)]
    wide = [("cyaan", arc(s * 35, 30, 15, 18, 0, 360, 10)) for s in (-1, 1)]
    angry = [("rood", [(s * 58, 52), (s * 15, 34)]) for s in (-1, 1)] + [("cyaan", [(s * 35, 30), (s * 35, 10)]) for s in (-1, 1)]
    worried = [("cyaan", [(s * 58, 38), (s * 18, 54)]) for s in (-1, 1)] + [("cyaan", [(s * 35, 32), (s * 35, 12)]) for s in (-1, 1)]
    starry = [("wit", star(s * 36, 28, 24, 10)) for s in (-1, 1)]
    rolled = [("cyaan", arc(s * 35, 30, 17, 17, 0, 360, 10)) for s in (-1, 1)] + [("wit", [(s * 35 - 5, 43), (s * 35 + 5, 43)]) for s in (-1, 1)]
    grin = ("rood", [*arc(0, -8, 58, 58, 180, 360, 14), (-58, -8)])
    small = ("rood", arc(0, -15, 32, 25, 200, 340, 8))
    flat = ("rood", [(-35, -42), (35, -42)])
    sad = ("rood", arc(0, -65, 45, 32, 160, 20, 10))
    ooh = ("rood", arc(0, -42, 18, 22, 0, 360, 12))
    teeth = [("wit", [(-50, -18), (50, -18), (44, -52), (-44, -52), (-50, -18)]), ("wit", [(-47, -35), (47, -35)])]
    wobble = ("rood", [(-45 + 15 * i, -38 if i % 2 else -50) for i in range(7)])
    smirk = ("rood", [(-20, -45), (10, -45), (40, -28)])
    kiss = ("rood", [(-5, -22), (14, -31), (-3, -40), (14, -49), (-5, -58)])
    tongue = ("paars", [(-14, -58), *arc(0, -66, 14, 22, 180, 360, 6), (14, -58)])

    def tear(x, y, size=1.0):
        return ("blauw", [(x, y + 24 * size), (x - 10 * size, y), (x, y - 10 * size), (x + 10 * size, y), (x, y + 24 * size)])

    def small_face(*parts):
        """Iets kleiner en lager, met ruimte voor iets op het hoofd."""
        return [(c, [(x * 0.8, y * 0.8 - 20) for x, y in line]) for c, line in face(*parts)]
    hat = [("paars", [(-38, 50), (0, 112), (38, 50)]), ("cyaan", [(-20, 78), (24, 74)]), ("wit", arc(0, 112, 7, 7, 0, 360, 6))]
    zed = [("wit", [(x, y + s), (x + s, y + s), (x, y), (x + s, y)]) for x, y, s in ((55, 62, 22), (84, 88, 16))]
    faces = {
        "blij": face(*happy, SMILE), "smiley": ICONS["smiley"], "lachen": ICONS["lachen"], "knipoog": ICONS["knipoog"],
        "huilen van het lachen": face(*happy, grin, tear(-74, 0), tear(74, 0)), "verliefd": ICONS["verliefd"],
        "sterretjes in de ogen": face(*starry, grin), "zoentje": face(left_eye(), ("cyaan", [(20, 30), (52, 30)]), kiss, ("rood", heart_shape(52, -32, 17))),
        "cool": ICONS["cool"], "tong uit": ICONS["tong uit"],
        "gek doen": face(("cyaan", arc(-35, 30, 20, 22, 0, 360, 12)), ("cyaan", [(20, 30), (52, 30)]), SMILE, tongue),
        "feestneus": small_face(*happy, grin) + hat, "engeltje": small_face(*closed, SMILE) + [("cyaan", arc(0, 88, 48, 13, 0, 360, 18))],
        "duiveltje": [("paars", line) if c == "geel" else (c, line) for c, line in small_face(*angry, SMILE)]
                     + [("rood", [(s * 28, 50), (s * 62, 92), (s * 58, 30)]) for s in (-1, 1)],
        "nerd": face(*[("wit", arc(s * 36, 28, 27, 25, 0, 360, 14)) for s in (-1, 1)], ("wit", [(-9, 28), (9, 28)]),
                     *[("cyaan", [(s * 36, 36), (s * 36, 20)]) for s in (-1, 1)], SMILE, ("wit", [(-10, -54), (-10, -68), (10, -68), (10, -54)])),
        "blozen": face(*closed, small, *[("paars", [(s * 62 - 8, -8), (s * 62 + 2, 6)]) for s in (-1, 1)],
                       *[("paars", [(s * 62 + 4, -8), (s * 62 + 14, 6)]) for s in (-1, 1)]),
        "grijns": face(*dots, *teeth), "ondeugend": face(*[("cyaan", [(s * 35 - 16, 34), (s * 35 + 16, 34), (s * 35 + 6, 20)]) for s in (-1, 1)], smirk),
        "neutraal": face(*dots, flat), "ogen rollen": face(*rolled, flat),
        "nadenken": face(("cyaan", [(-52, 52), (-20, 60)]), *dots, smirk, ("wit", [(-30, -98), (-38, -62), (-8, -60), (-24, -72), (-6, -98)])),
        "stil": face(*dots, ("wit", [(-45, -40), (45, -40)]), *[("wit", [(x, -30), (x, -50)]) for x in (-30, -10, 10, 30)]),
        "slapen": face(*closed, ooh) + zed, "verdrietig": ICONS["verdrietig"],
        "traan": face(*worried, sad, tear(-38, -22)),
        "huilen": face(*closed, ("rood", [*arc(0, -62, 38, 34, 180, 0, 10), (-38, -62)]),
                       *[("blauw", [(s * x, 14), (s * x, -62 if x < 40 else -48)]) for s in (-1, 1) for x in (28, 46)]),
        "bang": face(*worried, wobble), "verbaasd": ICONS["verbaasd"], "schrikken": face(*wide, ("rood", arc(0, -46, 24, 34, 0, 360, 14))),
        "boos": [("rood", line) if c == "geel" else ("geel", line) if c == "rood" else (c, line) for c, line in face(*angry, sad)],
        "ontploft hoofd": [("geel", arc(0, -15, 82, 78, 160, 380, 22)), *[(c, [(x, y - 15) for x, y in p]) for c, p in (*wide, ooh)],
                           *rays(0, 25, 42, 78, ("rood", "geel", "wit"), 12)[1:6]],
        "misselijk": [("groen", line) if c == "geel" else (c, line) for c, line in face(*closed, wobble)],
        "koud": [("cyaan", line) if c == "geel" else ("wit", line) if c == "cyaan" else (c, line) for c, line in face(*dots, *teeth)],
        "warm": [("rood", line) if c == "geel" else ("geel", line) if c == "rood" else (c, line) for c, line in face(*worried, ooh, tear(-66, 30), tear(68, -5))],
        "duizelig": face(*crosses, ooh), "opgelucht": face(*closed, small, tear(70, 40)),
        "clown": face(*dots, grin, ("rood", arc(0, 5, 15, 15, 0, 360, 10)), *[("blauw", arc(s * 88, 50, 24, 24, 0, 360, 10)) for s in (-1, 1)]),
        "doodshoofd": ICONS["doodshoofd"], "hart": ICONS["hart"],
        "twee harten": [("paars", heart_shape(-28, -18, 62)), ("rood", heart_shape(56, 52, 36))],
        "hart met pijl": [("rood", heart_shape(0, 8, 80)), ("wit", [(-95, -60), (-48, -30)]), ("wit", [(38, 25), (95, 62), (78, 66)]),
                          ("wit", [(95, 62), (92, 44)])],
        "ster": ICONS["ster"], "honderd": [("rood", line) for line in ([(-78, 35), (-60, 55), (-60, -25)], arc(-14, 15, 24, 40, 0, 360, 16),
                                           arc(48, 15, 24, 40, 0, 360, 16), [(-75, -48), (75, -40)], [(-55, -70), (60, -62)])],
        "proost": ICONS["proost"], "taart": ICONS["taart"], "cadeau": ICONS["cadeau"], "vuurwerk": ICONS["vuurwerk"],
        "muzieknoot": ICONS["muzieknoot"], "zon": ICONS["zon"], "sneeuwvlok": ICONS["sneeuwvlok"], "kerstboom": ICONS["kerstboom"],
        "bliksem": ICONS["bliksem"],
    }
    result = [icon_step(name, shapes) for name, shapes in faces.items()]
    lucide = {row[0]: row[2] for row in read_json(ROOT / "lucide_iconen.json", {}).get("iconen", [])}
    letters = {"r": "rood", "g": "groen", "b": "blauw", "y": "geel", "c": "cyaan", "p": "paars", "w": "wit"}
    for name, (source, colors) in LUCIDE_EMOJI.items():
        if source in lucide:
            strokes = [(COLORS[letters[colors[min(i, len(colors) - 1)]]], [(line[j], line[j + 1]) for j in range(0, len(line), 2)])
                       for i, line in enumerate(lucide[source])]
            result.append({"soort": "tekening", "naam": name, "punten": drawing_points(strokes), "kanalen": {}, "seconden": 5})
    return result


def preset_steps():
    """Naam -> reeks beelden die samen een klein verhaaltje vormen."""
    def move(shapes, zoom=3.0, dx=0, dy=0):
        return [(c, [(x * zoom + dx, y * zoom + dy) for x, y in line]) for c, line in shapes]

    def step(name, seconds, shapes, **channels):
        return {"soort": "tekening", "naam": name, "kanalen": {k[1:]: v for k, v in channels.items()},
                "seconden": seconds, "punten": drawing_points([(COLORS[c], line) for c, line in shapes])}

    def story(name, *parts):
        return [step(f"{name} {i}", seconds, shapes, **(more[0] if more else {}))
                for i, (seconds, shapes, *more) in enumerate(parts, 1)]
    feast = {s["naam"]: s for s in feast_steps()}
    emoji = {s["naam"]: s for s in emoji_steps()}

    def mix(*names):
        return [{**feast[n], "seconden": 4} for n in names]
    order = ("rood", "geel", "groen", "cyaan", "blauw", "paars")
    bow = [(c, arc(0, -140, 300 - 30 * i, 300 - 30 * i, *((180, 0) if i % 2 == 0 else (0, 180)), 12))
           for i, c in enumerate(order)]
    # onweer
    cloud = [("wit", [*arc(-110, 90, 80, 75, 235, 80, 6), *arc(0, 140, 105, 100, 150, 30, 7),
                      *arc(110, 90, 80, 75, 100, -55, 6), (-156, 29)])]
    bolt = [("geel", [(20, 20), (-50, -120), (15, -120), (-40, -280), (90, -80), (25, -80), (70, 20)])]
    rain = [("blauw", [(x, -20 - 50 * (i % 2)), (x - 35, -120 - 50 * (i % 2))]) for i, x in enumerate(range(-120, 161, 70))]
    # zonsopkomst
    ground = [("groen", [(-300, -120), (300, -120)])]

    def sunrise(height, beams):
        low = math.degrees(math.asin(max(-1, min(1, (-120 - height) / 110))))
        body = [("geel", arc(0, height, 110, 110, low, 180 - low, 20))]
        spokes = [("rood", [(150 * math.cos(a), height + 150 * math.sin(a)), (220 * math.cos(a), height + 220 * math.sin(a))])
                  for a in (math.radians(d) for d in range(0, 181, 30))]
        return [*ground, *body, *(spokes if beams else [])]
    # vuurpijl
    rocket = [("rood", [(-28, -50), (-28, 30), (0, 80), (28, 30), (28, -50), (-28, -50)]),
              ("geel", [(-14, -50), (0, -110), (14, -50)])]
    colors = ("rood", "geel", "groen", "cyaan", "paars")
    # klok
    dial = [("cyaan", arc(0, 0, 290, 290, 90, 450, 32)),
            *[("wit", [(270 * math.cos(a), 270 * math.sin(a)), (235 * math.cos(a), 235 * math.sin(a))])
              for a in (0, math.pi / 2, math.pi, math.pi * 1.5)]]

    def clock(minutes):
        a, b = math.radians(90 + 6 * minutes), math.radians(90 + minutes / 2)
        return [*dial, ("geel", [(0, 0), (215 * math.cos(a), 215 * math.sin(a))]),
                ("rood", [(0, 0), (135 * math.cos(b), 135 * math.sin(b))])]
    # glazen
    left = [(c, line) for c, line in ICONS["proost"][:4]]
    right = [(c, line) for c, line in ICONS["proost"][4:8]]
    # bloem
    stem = [("groen", [(0, -300), (0, -60)])]
    leaves = [("groen", [(0, -200), (-70, -140), (-90, -180), (0, -200)]), ("groen", [(0, -160), (70, -100), (90, -140), (0, -160)])]
    bloom = [("paars", [((95 + 45 * math.cos(6 * a)) * math.cos(a), 80 + (95 + 45 * math.cos(6 * a)) * math.sin(a))
                        for a in (2 * math.pi * i / 48 for i in range(49))]), ("geel", arc(0, 80, 32, 32, 0, 360, 12))]
    # ballonnen, taart, cadeau, sterren
    def balloon(x, y, color):
        return [(color, arc(x, y, 60, 75, -90, 270, 18)), ("wit", [(x, y - 75), (x + 15, y - 120), (x - 10, y - 165)])]
    trio = ((-180, 0, "rood"), (0, 60, "geel"), (180, -20, "blauw"))
    cake, gift = ICONS["taart"], ICONS["cadeau"]
    box_only = [("rood", [(-75, -85), (75, -85), (75, 10), (-75, 10), (-75, -85)]), ("geel", [(0, -85), (0, 10)])]
    lid = [("rood", [(-85, 45), (75, 75), (69, 100), (-90, 70), (-85, 45)])]
    places = ((0, 40, 90), (-210, 170, 60), (210, 150, 65), (-190, -150, 60), (180, -170, 70), (0, -220, 50), (20, 240, 50))
    stars = [("geel" if i % 2 == 0 else "wit", star(x, y, size, size * 0.42)) for i, (x, y, size) in enumerate(places)]
    old = text_points("2026", "blauw", 300, thin=True)
    crossed = step("2026 doorgestreept", 1.5, [("rood", [(-320, -110), (320, 110)]), ("rood", [(-320, 110), (320, -110)])])
    crossed["punten"] = fit_points([*old, *crossed["punten"]])
    fireworks = [s for s in countdown_steps() if s["soort"] == "figuren" and s["naam"].startswith("Fireworks")]
    pick = [s for word in ("gold shell", "green shell", "blue shell", "comet", "volley_cool")
            for s in fireworks if s["naam"].endswith(word)]
    return {
        "Aftellen 10 tot 1": digits(),
        "3, 2, 1, GO!": [text_step("3", 1, "rood"), text_step("2", 1, "geel"), text_step("1", 1, "groen"),
                         text_step("GO!", 3, "wit", motion="zoomen")],
        "Regenboog kleur voor kleur": story("regenboog kleur", *[(1.2, bow[:n]) for n in range(1, 6)], (4, bow)),
        "Onweer wordt regenboog": story("onweer", (1.2, cloud), (1.2, cloud + rain), (1.2, cloud + bolt), (1.2, cloud + rain),
                                        (1.2, cloud + bolt), (1.2, bow[:2]), (1.2, bow[:4]), (4, bow)),
        "Zonsopkomst": story("zonsopkomst", (1.2, ground), (1.2, sunrise(-170, False)), (1.2, sunrise(-90, False)),
                             (1.2, sunrise(0, False)), (4, sunrise(60, True))),
        "Vuurpijl": story("vuurpijl", (0.8, move(rocket, 1.3, 0, -190)), (0.8, move(rocket, 1.2, 0, -60)),
                          (0.8, move(rocket, 1.1, 0, 90)), (0.8, rays(0, 180, 10, 50, colors, 10)),
                          (0.8, rays(0, 100, 50, 130, colors, 15)), (3, rays(0, 0, 110, 300, colors, 20), {"k5": 30})),
        "Klok naar twaalf": [*story("klok", *[(1, clock(n)) for n in (5, 4, 3, 2, 1)], (1.5, clock(0))),
                             text_step("2027", 4, "geel", motion="munt")],
        "2026 wordt 2027": [text_step("2026", 2, "blauw"), crossed, text_step("2027", 5, "groen", motion="munt")],
        "Proosten": story("proosten", (1, move(left, 2.2, -110) + move(right, 2.2, 110)),
                          (1, move(left, 2.4, -50) + move(right, 2.4, 50)), (3, move(ICONS["proost"], 3), {"k5": 110})),
        "Hart gaat kloppen": story("hart", *[(0.8, [("rood", heart_shape(0, 10, n))]) for n in (60, 130, 200)],
                                   (4, [("rood", heart_shape(0, 15, 280)), ("paars", heart_shape(0, 15, 190))], {"k5": 110})),
        "Bloem groeit": story("bloem", (1, stem), (1, stem + leaves), (1, stem + leaves + [("paars", arc(0, -10, 45, 50, 0, 360, 14))]),
                              (4, stem + leaves + bloom, {"k11": 60})),
        "Ballonnen stijgen op": story("ballonnen", *[(1.5, [s for x, y, c in trio for s in balloon(x, y + up, c)])
                                                     for up in (-130, -60, 10, 80, 150)]),
        "Kaarsjes uitblazen": story("kaarsjes", (2, move(cake)), (0.8, move(cake[:-1])), (0.8, move(cake[:-2])), (2, move(cake[:-3]))),
        "Cadeau gaat open": story("cadeau", (1.5, move(gift)), (1, move(box_only + lid)),
                                  (3.5, move(box_only) + [("geel", star(0, 180, 110, 45)), *rays(0, 180, 130, 158, ("wit", "cyaan"), 8)])),
        "Smiley knipoogt": story("smiley", *[(s, move(ICONS[n])) for s, n in (
            (1.5, "smiley"), (1.2, "knipoog"), (1.5, "smiley"), (1.2, "knipoog"), (3, "lachen"))]),
        "Sterren verschijnen": story("sterren", *[(1.3, stars[:n]) for n in (1, 3, 5)], (4, stars, {"k5": 110})),
        "Vuurwerkshow": [{**s, "seconden": 4} for s in pick],
        "Feestmix rustig": mix("zwevende spiraal", "draaiend hart", "kantelende spiraal", "tuimelbloem", "bogen"),
        "Feestmix snel": mix("vierkante draaikolk", "ventilator", "ninjaster", "propeller", "zaagblad"),
        "Emoji-parade": [{**emoji[n], "seconden": 1.8} for n in (
            "blij", "huilen van het lachen", "verliefd", "cool", "feestneus", "duim omhoog", "bier", "hart") if n in emoji],
        "Wervelwinden": mix("dust devil", "paarse wervelwind", "vierkante draaikolk", "tornado op reis"),
    }


def make_pages():
    """Paginanaam -> stappen."""
    icon_page = {name: icon_step(name, shapes) for name, shapes in ICONS.items()}
    icon_page.update({name: icon_step(name, from_repo(*how)) for name, how in MORE_ICONS.items()})
    colors = [c for c in COLORS if c != "wit"]

    def words(*texts):
        return [text_step(text, 5, colors[i % len(colors)]) for i, text in enumerate(texts)]

    def figures(group, numbers):
        return [figure_step(group, n) for n in numbers if addressable(FIGURES[group], n)]
    new_year = [*digits(), *words("2027", "GELUKKIG NIEUWJAAR", "PROOST!", "DAG 2026", "BIJNA!", "NOG EVEN",
                                  "HOERA!", "HAPPY NEW YEAR", "KUSJES!", "OP NAAR BUITEN!"),
                *[icon_page[n] for n in ("proost", "vuurwerk", "vuurpijl", "twaalf uur", "hart", "ster")],
                *[s for s in countdown_steps() if s["naam"].startswith("Fireworks")]]
    party = words("DANS!", "SPRING!", "HANDEN OMHOOG", "HARDER!", "ZING MEE", "WOW", "YES!", "NOG EEN KEER",
                  "LA LA LA", "HEY!", "HO!", "POLONAISE", "RUSTIG AAN", "PAUZE", "BAR OPEN", "OLIEBOLLEN!",
                  "SPELLETJE?", "WIE WINT?", "JOUW BEURT", "FOUT!", "GOED ZO!", "TOP 2000", "WELKOM", "TOT ZIENS")
    more_icons = repo_icon_steps()
    slow = {"dust_devil", "serpent", "liquid_sky", "stampede", "flock", "night_hunt"}
    return {"Laseranimaties": [effect_step("animaties", n) for n in range(1, EFFECTS_PER_FAMILY + 1)],
            "Laserlijnen": [effect_step("lijnen", n) for n in range(1, EFFECTS_PER_FAMILY + 1)],
            "Feest": feast_steps(), "Emoji": emoji_steps(), "Regenboog": rainbow_steps(),
            "Disco boven": disco_moving() + disco_steps(), "Patronen": pattern_steps(),
            "Meer patronen": library_steps(), "Icoontjes": list(icon_page.values()) + more_icons,
            "Vormen": [icon_step(name, shapes) for name, shapes in SHAPES.items()],
            "Teksten": party, "Oud en nieuw": new_year, "Aftelshow Engels": countdown_steps(),
            "Snelle reeksen": [sequence_step(n, 8) for n in choreo.SEQUENCES if n not in slow],
            "Lijnfiguren": figures("lijnen", range(48)), "Cirkelfiguren": figures("cirkels en spiralen", range(45)),
            "Stippen": figures("grote stippen", range(21)),
            "Bewegende figuren": figures("animaties 1", range(51)) + figures("animaties 2", range(14)),
            "Buiten": [effect_step("outdoor", n) for n in range(1, EFFECTS_PER_FAMILY + 1)]}


def ild_page():
    """Plaatjes uit de eigen ILD-set; een kapot bestand mag het starten nooit tegenhouden."""
    try:
        return check_steps(read_json(ILD_FILE, []))
    except Exception:
        return []


def live_cue(step, live, at=0, room=5.0):
    """Een stap met de live knoppen erop: kleur, grootte, plaats en beweging."""
    if step["soort"] == "effect":
        color = EFFECT_COLORS.get(live["kleur"], "original")
        commands = effect_commands(FAMILIES[step["groep"]], step["nummer"], color=color, size=round(live["grootte"] / 2),
                                   speed=live.get("snelheid", step["snelheid"]),
                                   sound_reactive=live.get("muziek", step["muziek"]), clear_playback=False)
        return show.Cue(at, "los", step_label(step), commands=commands)
    if step.get("boven"):          # blijft boven de hoofden: niet draaien, kantelen of naar beneden schuiven
        allowed = live["beweging"] in ("eigen", "geen", "golven")
        live = {**live, "y": max(0, live["y"]), "beweging": live["beweging"] if allowed else "eigen"}
    cue = step_cue(step, at, room)
    color, scale, motion = live["kleur"], live["grootte"] / 100, live["beweging"]
    speed = live.get("snelheid", 70)
    if cue.kind == show.FRAME:
        limit = art.PROJECTOR_LIMIT
        points = [[max(-limit, min(limit, round(x * scale + live["x"]))),
                   max(-limit, min(limit, round(y * scale + live["y"]))),
                   COLORS[color] if c and color != "eigen" else c, flag] for x, y, c, flag in cue.points]
        channels = {i: v for i, v in enumerate(cue.cnf or []) if v} if motion == "eigen" else MOTIONS[motion]
        turning = channels.get(6, 0)
        channels = {i: v if i == 5 else with_speed(v, speed) for i, v in channels.items()}
        if turning >= 128:                          # draairichting behouden: 192 en hoger is linksom
            start = 192 if turning >= 192 else 128
            channels[6] = max(start + 2, min(start + 62, round(start + (turning - start) * speed / 70)))
        return show.frame(at, cue.label, points, channels or None)
    if cue.kind == show.BUILTIN:
        scenes = []
        for scene in cue.program_scenes:
            channels = dict(scene.channels)
            if color in FIGURE_COLORS:
                channels["color"] = FIGURE_COLORS[color]
            if scale < 1:
                channels["size"] = min(230, max(channels.get("size", 0), round((1 - scale) * 200)))
            channels.update(FIGURE_MOTIONS.get(motion, {}))
            channels = {k: v if k in ("color", "size") else with_speed(v, speed) for k, v in channels.items()}
            seconds = scene.seconds
            if len(cue.program_scenes) > 1:
                seconds = max(0.1, min(25.5, round(seconds * 70 / speed, 1)))
            scenes.append(Scene(scene.group, scene.picture, seconds, channels))
        return show.program(at, cue.label, scenes)
    return cue


def music_scenes(feed):
    """Een rondje van een tel: bas = grootte, midden = draaisnelheid, hoog = kleur."""
    beat = 60 / feed["bpm"]
    count = max(3, min(7, round(beat / 0.1)))
    seconds = max(0.1, round(beat / count, 1))
    group, picture = feed["figuur"]
    bass, mids, treble = feed["bas"], feed["midden"], feed["hoog"]
    small = 200 * (1 - feed["grootte"] / 100)
    depth = (25 + 95 * bass) if bass > 0.05 else 0
    channels = {"rotate": (194 if feed["linksom"] else 130) + round(58 * mids)}
    if treble > 0.6:
        channels.update(color=OWN, flow=130 + round(110 * treble))
    else:
        tints = [48, 32, 64, 0, 16]                     # blauw, paars, groen, wit, rood
        channels["color"] = OWN if treble > 0.45 else tints[feed["kleur"] % (2 if treble < 0.2 else 5)]
    if feed["golf"]:
        channels["wave"] = 130 + round(30 * bass)
    return [Scene(group, picture, seconds, {**channels, "size": min(215, round(small + depth * (i / (count - 1)) ** 0.6))})
            for i in range(count)]


def cue_commands(cue):
    if cue.kind in (show.FRAME, show.BLACKOUT):
        show.encode(cue)
    return full_commands(cue)


# ---------------------------------------------------------------- muziek

class Loudness:
    """Geluidssterkte van een nummer, zoals het venster die doorgeeft: 10 metingen per seconde."""

    def __init__(self, name, levels):
        self.path, self.levels, self.seconds = name, levels, len(levels) / 10

    def loudness(self, start, end):
        part = self.levels[int(start * 10):max(int(start * 10) + 1, int(end * 10))]
        return sum(part) / len(part) if part else 0.0


def laser_scenes(steps):
    """De figuren van een show als programma dat de laser zelf afspeelt: hoogstens 20 beelden, geen tekst."""
    scenes, skipped = [], []
    for step in steps:
        if step["soort"] == "figuur":
            left = step["seconden"]
            while left >= 0.1:
                part = step_cue({**step}, 0).program_scenes[0]
                scenes.append(Scene(part.group, part.picture, round(min(left, 25), 1), part.channels))
                left -= 25
        elif step["soort"] in ("reeks", "figuren"):
            scenes += step_cue(step, 0).program_scenes
        else:
            skipped.append(step_label(step))
    if not scenes:
        raise ValueError("Er zitten geen figuren of reeksen in je show. Tekst en tekeningen kan de laser niet als "
                         "programma bewaren.")
    if len(scenes) > MAX_SCENES:
        raise ValueError(f"Dit zijn {len(scenes)} beelden en de laser kan er {MAX_SCENES} bewaren. Een reeks telt als "
                         "7 tot 20 beelden, een losse figuur als 1.")
    return scenes, skipped


def beat_steps(audio, bpm, first_beat):
    """Vult een heel nummer: rustige beelden bij zachte stukken, snelle figuren bij harde."""
    beat = 60 / bpm
    bar = 4 * beat
    pages, feast = make_pages(), feast_steps()
    calm = pages["Icoontjes"][:24] + pages["Patronen"] + [figure_step("cirkels en spiralen", n) for n in range(0, 44, 5)]
    moves = [s for s in feast if s["soort"] == "figuren"]
    loud = [s for s in moves if any(v >= 205 for scene in s["beelden"] for v in scene[3].values())]
    middle = [s for s in moves if s not in loud]
    first_beat %= bar
    bars = [first_beat + i * bar for i in range(int((audio.seconds - first_beat) / bar))]
    if len(bars) < 2:
        raise ValueError("Dit nummer is te kort om een show van te maken.")
    levels = [audio.loudness(t, t + bar) for t in bars]
    order = sorted(levels)
    low, high = order[len(order) // 3], order[2 * len(order) // 3]
    steps = [{"soort": "donker", "seconden": round(first_beat, 3)}] if first_beat >= 0.5 else []
    chosen, index = random.Random(audio.path), 0
    last = None
    while index < len(bars):
        level = levels[index]
        jump = index > 0 and level > 1.5 * levels[index - 1] and level >= high
        kind, length = ((calm, 4) if level <= low else (middle, 2) if level < high else (loud, 1))
        end = index + 1
        while end < min(len(bars), index + length) and not levels[end] > 1.5 * level:
            end += 1
        if jump:
            step = next(s for s in feast if s["naam"] == "snelle stralen")
        else:
            step = chosen.choice([s for s in kind if step_label(s) != last])
        last = step_label(step)
        steps.append({**step, "seconden": round((end - index) * bar, 4)})
        index = end
    if first_beat < 0.5:
        steps[0]["seconden"] += first_beat
    steps.append({"soort": "donker", "seconden": 2})
    return steps


def on_beat(steps, bpm, first_beat):
    """Legt elke wissel op de dichtstbijzijnde tel; een beeld duurt minstens een tel."""
    beat = 60 / bpm
    result, edge, new_edge = [], 0.0, 0.0
    for step in steps:
        edge += step["seconden"]
        number = round((edge - first_beat) / beat)
        target = first_beat + number * beat
        while target < new_edge + beat * 0.99:
            target += beat
        result.append({**step, "seconden": round(target - new_edge, 4)})
        new_edge = target
    return result


# ---------------------------------------------------------------- bluetooth

SELECT_DRAW = select(8)


def keep_awake(on):
    if sys.platform == "win32":
        ctypes.windll.kernel32.SetThreadExecutionState(0x80000003 if on else 0x80000000)


def on_battery():
    """Draait deze laptop op de accu? False bij een pc, aan de lader, of als het niet te zien is."""
    if sys.platform != "win32":
        return False
    status = (ctypes.c_ubyte * 12)()
    return bool(ctypes.windll.kernel32.GetSystemPowerStatus(ctypes.byref(status))) and status[0] == 0


class Laser(threading.Thread):
    """Houdt de verbinding open. Alleen de nieuwste opdracht telt; Uit gaat altijd voor."""

    def __init__(self, address, report):
        super().__init__(daemon=True)
        self.address, self.report = address, report
        self.lock = threading.Lock()
        self.job = None
        self.busy = False          # een opdracht is opgepakt en nog niet klaar
        self.quit = False
        self.lost = False
        self.client = None
        self.name = None           # bluetooth-naam en adres van de verbonden laser
        self.connected_to = None
        self.found = None          # lasers van de laatste zoekactie: [{"naam", "adres", "sterkte"}]
        self.ever = False          # is er al een keer verbinding geweest?
        self.is_on = False
        self.size = None
        self.in_show = False
        self.want_size = None      # gevraagd projectieformaat, wordt tussendoor ingesteld
        self.drawn = True          # kan er een zichtbare tekening in het geheugen van de laser staan?
        self.confirm = 0           # na een animatie nog een keer de tekenstand kiezen
        self.clean = False         # staat de laser klaar met een leeg beeld?
        self.rssi = None           # signaalsterkte in dBm, gemeten vlak voor het verbinden
        self.pace = []             # hoeveel trager dan normaal de laatste opdrachten gingen
        self.owed = False          # uitzetten lukte niet: opnieuw proberen zodra de laser er weer is
        self.owed_next = self.owed_until = 0
        self.filling = False       # draait het tussenprogramma?
        self.musical = False       # draait de live muziekstand?
        self.around = None         # hoeveel bluetooth-apparaten er bij het zoeken langskwamen
        self.nearby = None         # lasers die langskwamen bij de laatste poging tot verbinden
        self.missed = 0            # vragen waarop de laser niet antwoordde
        self.pinged = 0
        self.mode = None           # stand waarin wij de laser het laatst zetten

    # Vanuit het venster:
    def show(self, label, commands):
        with self.lock:
            self.job = (label, commands)

    def off(self):
        with self.lock:
            self.job = ("Uit", None)

    def close(self):
        with self.lock:
            self.job, self.quit = ("Uit", None), True

    # In de achtergrond:
    def run(self):
        if sys.platform == "win32":
            ctypes.windll.winmm.timeBeginPeriod(1)   # nauwkeurige pauzes, nodig voor de maat van de show
        asyncio.run(self.loop())

    def take(self):
        with self.lock:
            job, self.job = self.job, None
            self.busy = job is not None
            return job

    def idle(self):
        with self.lock:
            return self.job is None and not self.busy

    def replaced(self):
        with self.lock:
            return self.job is not None

    def on_lost(self):
        self.lost = True

    def not_found(self):
        """Waarom er geen laser is: bluetooth zelf, of alleen de laser."""
        if self.around == 0:
            return "je computer ziet geen enkel bluetooth-apparaat. Zet bluetooth op de computer uit en weer aan."
        return "geen laser gevonden. Staat hij aan, en is de app op je telefoon dicht?"

    async def search(self):
        """Zoekt lasers in de buurt. Een verbonden laser zendt niets uit; die zetten we er zelf bij."""
        self.report("Laser zoeken...", "bezig")
        seen = await BleakScanner.discover(timeout=6, return_adv=True)
        self.around = len(seen)
        lasers = [{"naam": d.name or a.local_name, "adres": d.address, "sterkte": a.rssi} for d, a in seen.values()
                  if (d.name or a.local_name or "").startswith(DEVICE_NAME)]
        if self.client and not self.lost and all(s["adres"] != self.connected_to for s in lasers):
            lasers.append({"naam": self.name, "adres": self.connected_to, "sterkte": 0})
        self.found = sorted(lasers, key=lambda s: -s["sterkte"])
        return self.found

    async def connect(self, chosen=None):
        """chosen: {"naam", "adres"}. Anders de laser van de vorige keer, en anders de enige die in de buurt is."""
        if self.client and not self.lost and (not chosen or chosen["adres"] == self.connected_to):
            return
        await self.disconnect()
        saved = {"naam": DEVICE_NAME, "adres": self.address} if self.address else read_json(LASER_FILE, None)
        target = chosen or saved
        if target:
            self.report("Verbinden...", "bezig")
            try:
                return await self.connect_to(target)
            except (BleakError, TimeoutError):
                if self.address or chosen or self.ever:
                    raise                               # tijdens een show niet ook nog gaan zoeken
        lasers = self.nearby if target and self.nearby is not None else await self.search()
        if not lasers:
            raise RuntimeError(self.not_found())
        if len(lasers) > 1:
            raise RuntimeError("meer lasers gevonden. Kies er een bij Instellen.")
        self.report("Verbinden...", "bezig")
        await self.connect_to(lasers[0])

    async def sight(self, address):
        """Zoekt de laser op en onthoudt hoe sterk hij binnenkomt. Dat kan alleen voor het verbinden.

        Andere lasers die langskomen onthouden we meteen, dan hoeft er daarna niet nog eens gezocht te worden.
        """
        seen, others, around = {}, {}, set()
        self.nearby = None

        def match(device, advert):
            name = device.name or advert.local_name or ""
            if name.startswith(DEVICE_NAME):
                others[device.address] = {"naam": name, "adres": device.address, "sterkte": advert.rssi}
            around.add(device.address)
            if device.address.lower() != address.lower():
                return False
            seen["rssi"] = advert.rssi
            return True
        device = await BleakScanner.find_device_by_filter(match, timeout=20 if self.in_show else 8)
        self.around = len(around)
        if device is None:
            self.nearby = self.found = sorted(others.values(), key=lambda s: -s["sterkte"])
            raise BleakDeviceNotFoundError(address, f"Device with address {address} was not found.")
        return device, seen["rssi"]

    def signal(self):
        """Bereik van 0 (geen verbinding) tot 5. Sterkte bij het verbinden, minder als opdrachten nu traag aankomen."""
        if self.client is None or self.lost:
            return {"niveau": 0, "dbm": None, "traag": False}
        level = 4 if self.rssi is None else next((n for n, edge in ((5, -62), (4, -70), (3, -78), (2, -86)) if self.rssi >= edge), 1)
        late = sorted(self.pace)[len(self.pace) // 2] if len(self.pace) >= 3 else 1
        level -= 0 if late < 1.2 else 1 if late < 1.45 else 2
        return {"niveau": 1 if self.missed else max(1, level), "dbm": self.rssi, "traag": late >= 1.2 or self.missed > 0}

    async def ping(self):
        """Even vragen of de laser er nog is. Alleen als er niets beweegt en er niets te doen is."""
        client, self.pinged = self.client, time.monotonic()
        try:
            client._chunks.clear()
            client._done.clear()
            await self.plain(query_command([random.randrange(256) for _ in range(4)]))
            until = time.monotonic() + 1.5
            while not client._done.is_set():
                if self.replaced() or self.lost:
                    return
                if time.monotonic() > until:
                    self.missed += 1
                    return
                await asyncio.sleep(0.02)
            self.missed = 0
        except AttributeError:
            return

    async def measure_job(self):
        """Verbreekt de verbinding en maakt hem opnieuw: alleen dan is de signaalsterkte te meten."""
        if self.client and not self.lost:
            await self.client.send(OFF)
            self.is_on = False
        await self.disconnect()
        await asyncio.sleep(1)
        self.report("Bereik meten...", "bezig")
        await self.connect()
        self.report("Verbonden", "uit")

    async def connect_to(self, target):
        device, rssi = await self.sight(target["adres"]) if sys.platform == "win32" else (None, target.get("sterkte"))
        client = LaserClient(target["adres"], device=device, on_disconnect=self.on_lost)
        self.lost = False
        try:
            await client.__aenter__()
            if client.profile_name != "ff00":
                raise RuntimeError("dit apparaat is niet de laser")
            reply, raw = await client.query()
            if not reply.challenge_ok:
                raise RuntimeError("de laser weigert de verbinding")
            if (reply.device_type, reply.version) != (1, 2):
                raise RuntimeError(f"type {reply.device_type} versie {reply.version} wordt niet ondersteund")
        except BaseException:
            try:
                await client.__aexit__()
            except Exception:
                pass
            raise
        write_log(f"verbonden met {target['adres']}, signaal {rssi} dBm")
        plain_send = self.plain = client.send

        async def logged_send(command):
            started = time.monotonic()
            begin = max(started, getattr(client, "_last_send_end", 0) + show.COMMAND_GAP_SECONDS)
            await plain_send(command)
            usual = show.command_seconds(command) * client.write_delay / 0.03
            if usual > 0.12:                            # korte opdrachten zeggen niets
                self.pace = [*self.pace[-6:], (time.monotonic() - begin) / usual]
            write_log(f"{describe(command)} ({time.monotonic() - started:.2f} s)")
        client.send = logged_send
        client.write_delay = getattr(client, "write_delay", 0.03)
        self.rssi, self.pace, self.missed, self.pinged = rssi, [], 0, time.monotonic()
        self.client, self.is_on, self.ever = client, reply.device_on, True
        self.clean = False
        self.drawn = True                               # onbekend wat er nog in staat van een vorige keer
        self.name, self.connected_to = target.get("naam") or DEVICE_NAME, target["adres"]
        if not self.address:
            write_json(LASER_FILE, {"naam": self.name, "adres": self.connected_to})
        self.read_size(raw)

    async def search_job(self):
        """De zoekknop. Een enkele laser verbinden we meteen."""
        lasers = await self.search()
        if not lasers:
            raise RuntimeError(self.not_found())
        if not (self.client and not self.lost):
            if len(lasers) > 1:
                self.report("Kies hieronder je laser.", "uit")
                return
            await self.connect(lasers[0])
        self.report("Verbonden", "aan" if self.is_on else "uit")

    async def choose_job(self, target):
        if self.client and self.connected_to != target["adres"] and not self.lost:
            await self.client.send(OFF)                 # de vorige laser niet aan laten staan
        await self.connect(target)
        self.report("Verbonden", "aan" if self.is_on else "uit")

    def read_size(self, raw):
        settings = parse_device_state(raw).settings
        if settings:
            self.size = settings.display_size
        return settings

    async def set_size(self, size):
        """Verandert alleen het formaat; de andere instellingen gaan ongewijzigd terug."""
        _, raw = await self.client.query()
        settings = self.read_size(raw)
        if settings is None:
            raise RuntimeError("de laser gaf zijn instellingen niet door")
        before = settings.display_size
        await self.client.send(settings_with(settings, display_size=size))
        await asyncio.sleep(0.5)
        _, raw = await self.client.query()
        after = self.read_size(raw)
        if after is None or after.display_size != size:
            raise RuntimeError("de laser heeft het formaat niet overgenomen")
        self.report(f"Projectieformaat van {before} naar {size}", "aan" if self.is_on else "uit")

    async def resize_if_asked(self):
        size, self.want_size = self.want_size, None
        if size is not None:
            try:
                await self.set_size(size)
            except Exception as error:
                self.report(f"Formaat aanpassen lukt niet: {error}", "fout")

    async def film(self, scenes, label):
        """Snelle reeks beeld voor beeld vanaf de computer: trager, maar werkt als de laser de reeks niet snapt."""
        index = 0
        while True:
            scene = scenes[index % len(scenes)]
            single = Scene(scene.group, scene.picture, 25, scene.channels)
            if not await self.send_all([scenes_command([single]), enter_command()]):
                return
            self.report(f"Aan: {label} (via de computer)", "aan")
            left = 0.9
            while left > 0:                    # korte beelden overslaan, zodat het tempo ongeveer klopt
                left -= scenes[index % len(scenes)].seconds
                index += 1
            if not await self.pause(time.monotonic() + 0.35):
                return

    async def send_calm(self, command):
        """Net na een animatie heeft de laser het druk: dan wat meer rust tussen de pakketjes. Een getal is een pauze."""
        if not isinstance(command, str):
            await asyncio.sleep(command)
            return
        self.client.write_delay = 0.04
        try:
            await self.client.send(command)
        finally:
            self.client.write_delay = 0.03

    async def exit_test(self):
        """Per manier twee letters: een na een laseranimatie en een na een figuur. Elke letter is anders."""
        await self.connect()
        effect = effect_commands("animation", 6, speed=70, clear_playback=False)
        figure = [scenes_command([Scene(FIGURES["cirkels en spiralen"], 1, 25, figure_channels(60, 60))]), enter_command()]
        letters = iter("ABCDEF")
        await self.client.send(ON)
        for way in EXIT_WAYS:
            for name, moving in (("dansende man", effect), ("draaiend figuur", figure)):
                letter = next(letters)
                self.report(f"Test {way} van {len(EXIT_WAYS)}: eerst {name}, dan hoort er een {letter} te staan", "bezig")
                for command in [dark_command(), *moving]:
                    await self.client.send(command)
                if not await self.pause(time.monotonic() + 3):
                    return
                frame = cue_commands(show.frame(0, letter, text_points(letter, "groen", 300)))[0]
                for command in leave_effect(frame, way):
                    await self.send_calm(command)
                write_log(f"   nu hoort {letter} er te staan")
                self.is_on, self.mode = True, None
                if not await self.pause(time.monotonic() + 3.5):
                    return
        await self.client.send(OFF)
        self.is_on, self.mode, self.drawn, self.clean = False, None, True, False
        self.report("Test klaar. Kies bij Instellen welke manier werkte.", "uit")

    async def tidy(self):
        """Zet een leeg beeld klaar terwijl de laser uit staat, anders begint hij straks met het vorige beeld."""
        for command in (SELECT_DRAW, dark_command()):
            await self.client.send(command)
        self.mode, self.drawn, self.clean = None, False, True

    async def transmit(self, command):
        """Verstuurt een opdracht, en slaat het kiezen van de tekenstand over als we daar al in staan."""
        if command == SELECT_DRAW and self.mode == 8:
            return
        if command == ON and not self.is_on and not self.clean:
            await self.tidy()
        clean, self.clean = self.clean, command == ON and self.clean
        unknown = self.mode is None and not clean
        if (self.mode in EFFECT_MODES or unknown) and command.startswith("F0F1F2F3"):
            self.mode = None
            for step in leave_effect(command):
                await self.send_calm(step)
            self.is_on, self.mode, self.confirm, self.drawn = True, 8, 2, len(command) > 100
            return
        if command.startswith("C0C1C2C3") and int(command[8:10], 16) in EFFECT_MODES and self.drawn:
            await self.client.send(dark_command())
            self.drawn = False
        await self.client.send(command)
        if command.startswith("F0F1F2F3"):
            self.drawn = len(command) > 100
        if command == ON:
            self.is_on, self.mode = True, None
        elif command.startswith("C0C1C2C3"):
            self.mode = int(command[8:10], 16)

    async def auto(self, steps, live, beat):
        """Wisselt beelden op de maat. live en beat mogen tijdens het draaien veranderen."""
        await self.connect()
        if not self.is_on:
            await self.transmit(ON)
        previous, shown, index, version = None, None, 0, live.get("versie")
        while True:
            if beat["willekeurig"] and len(steps) > 1:
                step = random.choice([s for s in steps if s is not previous])
            else:
                step = steps[index % len(steps)]
                index += 1
            previous = step
            interval = beat["tellen"] * 60 / beat["bpm"]
            built = live.get("versie")
            cue = live_cue(step, live, room=max(1.5, interval))
            commands = [c for c in cue_commands(cue) if not (c == SELECT_DRAW and self.mode == 8)]
            # Figuren verschijnen al bij de eerste opdracht, tekeningen iets na de laatste.
            lead = show.command_seconds(commands[0]) if cue.kind == show.BUILTIN else show.cue_seconds(commands) + 0.2
            if self.mode in EFFECT_MODES and cue.kind in (show.FRAME, show.BLACKOUT):
                lead += max(0, leave_extra(commands[0]))
            earliest = time.monotonic() + show.COMMAND_GAP_SECONDS + lead
            count = math.ceil((earliest - beat["nul"]) / interval)
            until = beat["nul"] + count * interval - lead
            while time.monotonic() < until:
                if not await self.pause(min(until, time.monotonic() + 0.1)):
                    return
                if self.want_size is not None and until - time.monotonic() > 1.8:
                    await self.resize_if_asked()
                if shown and live.get("versie") != version:
                    again = cue_commands(live_cue(shown, live))
                    if until - time.monotonic() < show.cue_seconds(again) + 0.7:
                        continue               # te kort voor de volgende wissel, die krijgt de aanpassing ook
                    version = live.get("versie")
                    for command in again:
                        await self.transmit(command)
            if live.get("versie") != built:         # intussen iets aangepast: volgend beeld opnieuw opbouwen
                version = live.get("versie")
                commands = [c for c in cue_commands(live_cue(step, live, room=max(1.5, interval)))
                            if not (c == SELECT_DRAW and self.mode == 8)]
            shown = step
            for command in commands:
                await self.transmit(command)
            self.report(f"Op de maat ({beat['bpm']:.0f} BPM): {cue.label}", "aan")

    async def music(self, feed):
        self.musical = True
        try:
            await self.follow(feed)
        finally:
            self.musical = False

    async def follow(self, feed):
        """Figuren die meebewegen met geluid. Het venster vult feed; wij sturen op de tel steeds een nieuw rondje beelden.

        De laser herhaalt dat rondje zelf, dus hij pulseert door terwijl er niets over bluetooth gaat.
        """
        count = 0
        while not self.replaced():
            if time.monotonic() - feed["op"] > 60 and self.client is None:
                return
            try:
                await self.connect()
                if not self.is_on:
                    await self.transmit(ON)
                if time.monotonic() - feed["op"] > 5:
                    self.report("Geen geluid meer van het venster.", "bezig")
                    await self.execute("Uit", None)
                    return
                lead = show.command_seconds(scenes_command(music_scenes(feed)))
                beat = 60 / feed["bpm"]
                enter = feed["zeker"] or count % 12 == 0
                earliest = time.monotonic() + show.COMMAND_GAP_SECONDS + lead
                until = feed["nul"] + math.ceil((earliest - feed["nul"]) / beat) * beat - lead
                if not await self.pause(until):
                    return
                await self.transmit(scenes_command(music_scenes(feed)))
                if enter or self.mode != 7:
                    if self.replaced():
                        return
                    await self.transmit(enter_command())
                count += 1
                self.report(f"Live muziek: {feed['naam']}", "aan")
            except Exception as error:
                await self.disconnect()
                count = 0
                self.report(f"Verbinding hapert ({type(error).__name__}), opnieuw proberen...", "fout")
                await asyncio.sleep(1.5)

    async def pause(self, until):
        """Wacht tot een moment op time.monotonic(). False als er een nieuwe opdracht is."""
        while (left := until - time.monotonic()) > 0:
            if self.replaced():
                return False
            if self.lost:
                raise RuntimeError("verbinding verbroken")
            if self.want_size is not None and left > 1.8:
                await self.resize_if_asked()
            await asyncio.sleep(max(0, min(until - time.monotonic(), 0.05)))
        return not self.replaced()

    async def send_all(self, commands):
        """False als een nieuwe opdracht ertussen kwam."""
        await self.connect()
        for command in ([] if self.is_on else [ON]) + commands:
            if self.replaced():
                return False
            await self.transmit(command)
        return True

    async def party(self, seconds, end=None):
        """Wisselende figuren, tot er een nieuwe opdracht komt of tot moment `end`."""
        name = None
        while end is None or end - time.monotonic() > 5:
            name, commands = party_look(name)
            if not await self.send_all(commands):
                return False
            if end is None:
                self.report(f"Feestshow: {name}", "aan")
            until = time.monotonic() + seconds
            if not await self.pause(until if end is None else min(until, end)):
                return False
        return True

    async def between(self, messages, once=False):
        """Tussen twee shows: rustige figuren, met daartussen de goedgekeurde berichten. messages is de gedeelde lijst."""
        self.filling, name, turn = True, None, 0
        try:
            while not self.replaced():
                try:
                    waiting = next((m for m in messages if m["status"] == "goed"), None)
                    if once and not waiting:
                        await self.execute("Uit", None)
                        return
                    if waiting and (once or turn):
                        turn = 0
                        waiting["status"] = "nu"
                        done = await self.show_message(waiting)
                        waiting["status"] = "getoond" if done else "goed"
                        if not done:
                            return
                        continue
                    turn, (name, commands) = 1, party_look(name)
                    if not await self.send_all(commands):
                        return
                    self.report(f"Tussendoor: {name}", "aan")
                    until = time.monotonic() + (8 if waiting else 14)
                    while time.monotonic() < until:
                        if not await self.pause(min(until, time.monotonic() + 1)):
                            return
                        if any(m["status"] == "goed" for m in messages):
                            until = min(until, time.monotonic() + 5)
                except Exception as error:
                    await self.disconnect()
                    self.report(f"Verbinding hapert ({type(error).__name__}), opnieuw proberen...", "fout")
                    for message in messages:
                        if message["status"] == "nu":
                            message["status"] = "goed"
                    await asyncio.sleep(1.5)
        finally:
            self.filling = False

    async def show_message(self, message):
        """Toont een bericht en daarna van wie het is. False als er iets anders tussenkwam."""
        for text, color in ((message["tekst"], message["kleur"]), (message["naam"] and "- " + message["naam"], "wit")):
            for piece in split_text(text, lambda s: fits_card(s, 300)) if text else []:
                seconds = max(3.5, reading_time(piece))
                if not await self.send_all(cue_commands(step_cue(text_step(piece, seconds, color), 0, 1.2))):
                    return False
                self.report(f"Bericht: {piece}", "aan")
                if not await self.pause(time.monotonic() + seconds):
                    return False
        return True

    async def play(self, cues, midnight, title, party_seconds=0, repeat=0, end=0):
        """repeat: na zoveel seconden begint alles opnieuw (0 = een keer). end: tijdstip waarop het klaar is.
        """
        while await self.play_once(cues, midnight, title, party_seconds, end):
            if not repeat:
                if title in ("Show", "Aftelshow"):
                    await self.finish(title)
                return
            midnight += repeat
            party_seconds = 0

    async def finish(self, title):
        """Na een show gaat de laser uit, ook als de verbinding net op het eind wegviel."""
        until = time.monotonic() + 60
        while not self.replaced():
            try:
                await self.execute(title, None)
                if not self.replaced():
                    self.report(f"{title} klaar. De laser is uitgezet, controleer de muur.", "uit")
                return
            except Exception as error:
                await self.disconnect()
                if time.monotonic() > until:
                    raise
                self.report(f"Verbinding hapert ({type(error).__name__}), opnieuw proberen...", "fout")
                await asyncio.sleep(1)

    async def play_once(self, cues, midnight, title, party_seconds, end):
        """midnight op time.time(). Bij een verbroken verbinding gaat de show verder waar hij hoort te zijn.

        False als er een nieuwe opdracht kwam.
        """
        zero = time.monotonic() + midnight - time.time()
        start = zero + cues[0].send_start - 2
        moment = dt.datetime.fromtimestamp(midnight + cues[0].at)
        clock = moment.strftime("%H:%M:%S" if moment.date() == dt.date.today() else "%d-%m %H:%M:%S")
        if time.monotonic() < start:
            self.report(f"{title} staat klaar en begint om {clock}. Een andere knop stopt hem.", "bezig")
        waiting = complete = True
        todo = list(cues)
        while todo:
            try:
                await self.connect()
                if waiting:
                    if time.monotonic() < start:
                        self.report(f"{title} staat klaar en begint om {clock}. Een andere knop stopt hem.", "bezig")
                    if party_seconds and not await self.party(party_seconds, start):
                        return False
                    if not await self.pause(start):
                        return False
                    zero = time.monotonic() + midnight - time.time()   # klok nog een keer gelijkzetten
                    waiting = False
                if not self.is_on:
                    await self.transmit(ON)
                while todo:
                    cue = todo[0]
                    lands = time.monotonic() - zero + cue.seconds
                    # Te laat pas overslaan als het ook het volgende beeld in de weg zit; zo start een show direct.
                    if lands > cue.at + 0.5 and len(todo) > 1 and lands > todo[1].send_start - 0.3:
                        todo.pop(0)          # te laat voor dit beeld
                        complete = True
                        continue
                    if not await self.pause(zero + cue.send_start):
                        return False
                    for command in full_commands(cue) if complete else cue.commands:
                        await self.transmit(command)
                    complete = False
                    todo.pop(0)
                    if self.confirm and self.mode == 8 and not (cue.cnf and any(cue.cnf)):
                        # Voor de zekerheid: anders blijft bij een gemiste opdracht de hele rest van de show hangen.
                        until = time.monotonic() - zero + 0.6
                        if (todo[0].send_start if todo else end) > until:
                            await self.transmit(select(8, speed=51))
                            self.confirm -= 1
                    clock = f" {show.when(cue.at)[1:-3]}" if title == "Aftelshow" else ""
                    self.report(f"{title}{clock}: {cue.label}", "aan")
                if not await self.pause(zero + end):
                    return False
            except Exception as error:
                await self.disconnect()
                complete = True
                self.report(f"Verbinding hapert ({type(error).__name__}), opnieuw proberen...", "fout")
                until = time.monotonic() + (15 if waiting and start - time.monotonic() > 120 else 1.5)
                while time.monotonic() < until:
                    if self.replaced():
                        return False
                    await asyncio.sleep(0.05)
        self.report(f"{title} klaar. Het laatste beeld blijft staan.", "aan")
        return True

    async def disconnect(self):
        client, self.client, self.mode = self.client, None, None
        if client:
            try:
                await client.__aexit__()
            except Exception:
                pass

    async def execute(self, label, commands):
        if commands is None and self.quit and not self.client and not self.ever:
            return                                      # nooit verbonden geweest: er valt niets uit te zetten
        if not callable(commands):
            await self.connect()
        if commands is None:
            await self.client.send(OFF)
            self.is_on, self.mode, self.clean = False, None, False
            self.report("Uit-opdracht verstuurd. Controleer de muur.", "uit")
            if not self.quit and not self.replaced():
                await self.tidy()
                await self.client.send(OFF)             # voor de zekerheid: hij moet echt uit blijven
            return
        if callable(commands):
            self.in_show = True
            keep_awake(True)
            try:
                await commands(self)
            finally:
                keep_awake(False)
                self.in_show = False
            return
        self.report(f"Versturen: {label}", "bezig")
        if commands and not await self.send_all(commands):
            return
        if self.lost:
            raise RuntimeError("verbinding verbroken")
        if not commands and not self.is_on and not self.clean:
            await self.tidy()
            await self.client.send(OFF)
        self.report(f"Aan: {label}" if commands else "Verbonden", "aan" if self.is_on else "uit")

    async def pay_off(self):
        """De laser kan nog aan staan omdat Uit niet aankwam. Blijf het proberen tot hij er weer is."""
        try:
            await self.connect()
            if not self.replaced():
                await self.execute("Uit", None)
                self.owed = False
        except Exception as error:
            await self.disconnect()
            self.owed_next = time.monotonic() + 5
            self.owed = time.monotonic() < self.owed_until
            self.report(f"UIT IS NIET GELUKT, gebruik de knop op de laser. Fout: {self.not_found() if isinstance(error, BleakError) else error}", "fout")

    async def loop(self):
        while True:
            job = self.take()
            if job:
                if job[0] not in ("verbinding", "zoeken", "bereik"):
                    self.owed = False
                try:
                    await self.execute(*job)
                except Exception as error:
                    await self.disconnect()
                    self.is_on = False
                    prefix = "UIT IS NIET GELUKT, gebruik de knop op de laser. " if job[1] is None else ""
                    write_log(f"   {type(error).__name__}: {error} ({self.around} bluetooth-apparaten gezien)")
                    reason = ("geen antwoord. Is de laser aan en staat bluetooth op je telefoon uit?"
                              if isinstance(error, TimeoutError) else "bluetooth staat uit op deze computer. Zet het aan bij de instellingen van Windows."
                              if "NotAvailable" in type(error).__name__ else self.not_found()
                              if isinstance(error, BleakDeviceNotFoundError) else str(error) or type(error).__name__)
                    self.report(f"{prefix}Fout: {reason}", "fout")
                    if job[1] is None:
                        self.owed, self.owed_next, self.owed_until = self.ever, time.monotonic() + 3, time.monotonic() + 900
                    if self.quit:
                        return
            elif self.owed and not self.quit and time.monotonic() > self.owed_next:
                await self.pay_off()
            elif self.quit:
                await self.disconnect()
                self.report("", "klaar")
                return
            elif self.lost and self.client:
                await self.disconnect()
                self.report("Verbinding verbroken. De laser kan nog aan staan.", "fout")
            else:
                if self.want_size is not None and self.client:
                    await self.resize_if_asked()
                elif self.client and self.mode not in EFFECT_MODES and time.monotonic() - self.pinged > 12:
                    await self.ping()
                await asyncio.sleep(0.05)


# ---------------------------------------------------------------- opslag en namen

SHOW_DIR = ROOT / "shows_eigen"
NAMES = ROOT / "eigen_namen.json"
LANGUAGE_FILE = ROOT / "eigen_taal.json"
BUILD = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()[:12]      # zo herkennen we een oudere versie
WINDOW_FILE = ROOT / "eigen_venster.json"      # welk programma nu draait, zodat een tweede start dat venster opent
EXIT_FILE = ROOT / "eigen_overgang4.json"
PHOTOS = ROOT / "eigen_fotos"
THUMBS = ROOT / "thumbs"
EXTRA = ROOT / "lightelf_laser" / "custom_components" / "lightelf_laser"     # plaatjes, los te downloaden
# Opgezocht op de laser zelf: nummer -> (naam, plaatje uit de vergelijkbare set van het andere project).
ANIMATIONS = {1: ("bliksem", 2), 2: ("adelaar op tak", 21), 3: ("leeuw met vleugels", 19), 4: ("vliegtuig", 46),
              5: ("tulp gaat open", 6), 6: ("dansende man", 49), 7: ("rennende panter", None)}


def default_names():
    names = {f"effect:animaties:{n}": {"naam": name, "foto": photo} for n, (name, photo) in ANIMATIONS.items()}
    names["effect:lijnen:5"] = {"naam": "dansende golf", "foto": None}
    return names


def write_log(text):
    """Een regel in het logboek; het bestand blijft klein en een fout hier mag nooit een show storen."""
    try:
        if LOG_FILE.is_file() and LOG_FILE.stat().st_size > 1_000_000:
            LOG_FILE.replace(LOG_FILE.with_name("eigen_log_oud.txt"))
        with LOG_FILE.open("a", encoding="utf-8") as file:
            file.write(f"{dt.datetime.now():%d-%m %H:%M:%S.%f}"[:-4] + f" {text}\n")
    except OSError:
        pass


def describe(command):
    """Leesbare naam van een opdracht aan de laser."""
    data = bytes.fromhex(command)
    if command.startswith("C0C1C2C3"):
        return f"stand {data[4]}"
    if command.startswith("D0D1D2D3"):
        return "figuren " + " ".join(f"{data[i] / 10:g}" for i in range(19, len(data) - 4, 16)) + " s"
    return {"F0": "tekening", "B0": "aan" if command == ON else "uit", "A0": "scrolltekst"}.get(command[:2], command[:8]) + f" {len(data)} bytes"


def read_json(path, default):
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError:
        return default
    except (OSError, ValueError):
        path.replace(path.with_suffix(".kapot.json"))
        return default


WRITING = threading.Lock()


def write_json(path, data):
    path.parent.mkdir(exist_ok=True)
    with WRITING:                                       # twee keer tegelijk opslaan mag een bestand niet mengen
        temporary = path.with_suffix(".tijdelijk")
        temporary.write_text(json.dumps(data), encoding="utf-8")
        temporary.replace(path)


def safe_name(name):
    name = re.sub(r"[^\w .()-]", "", str(name)).strip(" .")[:80]
    if not name:
        raise ValueError("Geef een naam met letters of cijfers.")
    return name


def reading_time(text, tempo=1.0):
    """Seconden om een beeld rustig te lezen."""
    return round(max(2.5, 1.6 + 0.11 * len(text)) * tempo, 1)


def sing_text(text, capitals):
    """Maakt tekst tekenbaar: gewone aanhalingstekens, geen accenten, geen muzieknoten."""
    text = str(text).translate(str.maketrans({"\u2018": "'", "\u2019": "'", "\u201c": '"', "\u201d": '"', "\u2013": "-",
                                              "\u2014": "-", "\u2026": "..."}))
    text = "".join(c for c in unicodedata.normalize("NFKD", text) if " " <= c <= "~")
    text = " ".join(text.split())
    return text.upper() if capitals else text


def card_need(points):
    """Seconden die het vorige beeld minstens moet blijven staan om dit beeld te kunnen versturen."""
    writes = math.ceil((5 * points + 26) / 20)
    return writes * 0.032 + show.COMMAND_GAP_SECONDS + show.MIN_SLACK_SECONDS + 0.04


@lru_cache(maxsize=20000)
def points_needed(text, coarse):
    """Het kleinste aantal laserpunten waarmee deze tekst leesbaar te tekenen is."""
    return len(text_points(text, "wit", 300, coarse=coarse, count_only=True))


@lru_cache(maxsize=20000)
def text_height(text):
    return text_layout(text, 300)[0]


def fit_line(text, length):
    """Verdeelt een regel over beelden, met zo groot mogelijke letters die op tijd te versturen zijn.

    Geeft [(tekst, aantal punten, grof)].
    """
    words = text.split()
    best = None
    for smallest, budget, coarse in ((110, 105, False), (85, 125, False), (65, 145, False), (65, 145, True), (50, 158, True)):
        sizes = {}

        def points(first, last):
            """Punten van de woorden first tot last, of None als dat niet in een beeld past."""
            if (first, last) not in sizes:
                piece = " ".join(words[first:last])
                alone = last - first == 1
                fits = alone or text_height(piece) >= smallest
                count = points_needed(piece, coarse) if fits else 0
                fits = alone or (fits and count <= budget)
                sizes[first, last] = min(count, MAX_POINTS) if fits else None
            return sizes[first, last]
        # Zo min mogelijk beelden, en die zo gelijk mogelijk van lengte.
        plan = {0: (0, 0, None)}
        for last in range(1, len(words) + 1):
            for first in range(max(0, last - 9), last):
                if first in plan and points(first, last):
                    cost = (plan[first][0] + 1, plan[first][1] + len(" ".join(words[first:last])) ** 2, first)
                    if last not in plan or cost < plan[last]:
                        plan[last] = cost
        if len(words) not in plan:
            continue
        cards, last = [], len(words)
        while last:
            first = plan[last][2]
            cards.append((" ".join(words[first:last]), points(first, last), coarse))
            last = first
        cards.reverse()
        total = sum(card_need(c[1]) for c in cards)
        # Past niets echt goed, dan liefst wat op tijd is, en daarna zo min mogelijk gewissel.
        rank = max(total - length, 0), len(cards)
        if best is None or rank < best[0]:
            best = rank, cards
        if total <= length and (len(cards) == 1 or length / len(cards) >= 1.5):
            return cards
    return best[1] if best else [(piece, MAX_POINTS, True) for piece in split_text(text, lambda s: fits_card(s, 300))]


def spread_cards(cards, start, length, words):
    """Wanneer elk beeld van een regel het liefst begint; met woordtijden volgt het zijn eerste woord."""
    letters = sum(len(c[0]) + 2 for c in cards)
    moments, done, index = [], 0, 0
    for text, _points, _coarse in cards:
        moments.append(words[index][0] if words and index < len(words) else start + length * done / letters)
        done += len(text) + 2
        index += len(text.split())
    moments[0] = start
    return moments


def make_room(blocks):
    """Schuift krappe beelden iets eerder of later, zodat er geen enkel beeld wegvalt."""
    wished = [b["t"] for b in blocks]
    times = wished[:]
    for i in range(len(blocks) - 2, -1, -1):               # eerst: waar het kan wat eerder beginnen
        times[i] = max(0, min(times[i], max(times[i + 1] - blocks[i + 1]["nodig"], wished[i] - 0.8)))
    for i in range(1, len(blocks)):                        # daarna: wat dan nog knelt, wat later
        times[i] = max(times[i], times[i - 1] + blocks[i]["nodig"])
    shifted = 0
    for i, block in enumerate(blocks):
        end = block.pop("einde")
        if i + 1 < len(blocks) and (end > times[i + 1] or times[i + 1] - end < 0.6):
            end = times[i + 1]                             # aansluiten; een flits donker ertussen leest onrustig
        block["t"] = round(times[i], 3)
        block["seconden"] = round(max(0.5, end - times[i]), 3)
        shifted = max(shifted, abs(times[i] - wished[i]))
    for block in blocks:
        del block["nodig"]
    return shifted


def cut_show(steps, start):
    """De show vanaf tijdstip start; het eerste blok kan dus korter worden."""
    at = 0.0
    for index, step in enumerate(steps):
        left = at + step["seconden"] - start
        if left >= 0.5:
            rest = json.loads(json.dumps(steps[index:]))
            rest[0]["seconden"] = min(step["seconden"], left)
            if left < step["seconden"] - 0.01:
                rest[0].pop("middernacht", None)
            return rest, max(at, start)
        at += step["seconden"]
    raise ValueError("Daar is de show al voorbij. Zet de streep eerder.")


# ---------------------------------------------------------------- server voor het venster

MUSIC_KINDS = {".mp3", ".m4a", ".wav", ".flac", ".ogg", ".aac", ".opus", ".mp4", ".weba", ".webm"}
MAX_BUNDLE = 1_500_000_000


def store_music(name, body):
    """Bewaart muziek. Een ander nummer met dezelfde naam krijgt een volgnummer; geeft de gebruikte naam."""
    folder = SHOW_DIR / "muziek"
    folder.mkdir(parents=True, exist_ok=True)
    path, nr = folder / name, 2
    while path.is_file() and (path.stat().st_size != len(body) or path.read_bytes() != body):
        path = folder / f"{Path(name).stem[:68]} ({nr}){Path(name).suffix}"
        nr += 1
    if not path.is_file():
        temporary = path.with_name(path.name + ".tijdelijk")
        temporary.write_bytes(body)
        temporary.replace(path)
    return path.name


def music_files(music):
    """De bestanden die een show echt gebruikt."""
    songs = (music or {}).get("nummers") or []
    loose = [s.get("bestand") for s in songs]
    names = loose if songs and all(loose) else [*filter(None, loose), (music or {}).get("naam")]
    return list(dict.fromkeys(safe_name(n) for n in names if n))


def pack_show(data):
    """Show en muziek in een bestand (een gewone zip)."""
    steps, music = check_steps(data["stappen"]), data.get("muziek")
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w") as bundle:
        bundle.writestr("show.json", json.dumps({"soort": "lasershow", "versie": 1, "naam": str(data.get("naam") or "Show"),
                                                 "stappen": steps, "muziek": music}), zipfile.ZIP_DEFLATED)
        for name in music_files(music):
            path = SHOW_DIR / "muziek" / name
            if not path.is_file():
                raise ValueError(f"De muziek {name} is niet gevonden. Kies het nummer eerst opnieuw.")
            bundle.write(path, f"muziek/{name}", zipfile.ZIP_DEFLATED if path.suffix.lower() == ".wav" else zipfile.ZIP_STORED,
                         compresslevel=1)
    return buffer.getvalue()


def unpack_show(body, filename):
    """Pakt een showbestand uit. Alles wordt eerst gecontroleerd; pas daarna komt er iets op de schijf."""
    wrong = ValueError("Dit is geen showbestand, of het is beschadigd.")
    try:
        with zipfile.ZipFile(io.BytesIO(body)) as bundle:
            parts = {i.filename: i for i in bundle.infolist() if not i.is_dir()}
            if "show.json" not in parts or parts["show.json"].file_size > 60_000_000:
                raise wrong
            if sum(i.file_size for i in parts.values()) > MAX_BUNDLE:
                raise ValueError("Dit showbestand is te groot.")
            data = json.loads(bundle.read("show.json"))
            if not isinstance(data, dict) or data.get("soort") != "lasershow":
                raise wrong
            steps, music = check_steps(data["stappen"]), data.get("muziek")
            files = {}
            if music:
                numbers = ("t", "bpm", "eerste", "duur", "van", "knip", "heel", "in", "uit", "db", "spoor", "vroeg")
                for song in [music, *(music.get("nummers") or [])]:
                    for key in numbers:
                        if song.get(key) is not None:
                            song[key] = float(song[key])
                            if not math.isfinite(song[key]):
                                raise wrong
                    if song.get("spoor") is not None:
                        song["spoor"] = 1 if song["spoor"] else 0
                    song["naam"] = str(song["naam"])[:200]
                for name in music_files(music):
                    if Path(name).suffix.lower() not in MUSIC_KINDS or f"muziek/{name}" not in parts:
                        raise ValueError(f"De muziek {name} ontbreekt in dit bestand.")
                    files[name] = bundle.read(f"muziek/{name}")
    except (zipfile.BadZipFile, KeyError, TypeError, AttributeError, NotImplementedError, RuntimeError, UnicodeDecodeError,
            json.JSONDecodeError) as error:
        raise wrong from error
    renamed = {name: store_music(name, content) for name, content in files.items()}
    if music:
        for song in [music, *(music.get("nummers") or [])]:
            if song.get("bestand"):
                song["bestand"] = renamed[safe_name(song["bestand"])]
        if music.get("naam") and safe_name(music["naam"]) in renamed:
            music["naam"] = renamed[safe_name(music["naam"])]
    base = safe_name(data.get("naam") or Path(filename).stem)[:70]
    name, nr = base, 2
    while (SHOW_DIR / f"{name}.json").exists() or name in SHOWS:
        name, nr = f"{base} ({nr})", nr + 1
    write_json(SHOW_DIR / f"{name}.json", {"stappen": steps, "muziek": music})
    return name


class Control:
    """Alles wat het venster kan vragen. Elke methode do_... hoort bij een opdracht."""

    def __init__(self, address):
        self.status = {"tekst": "", "soort": "bezig"}
        self.laser = Laser(address, self.report)
        self.live = {"kleur": "eigen", "grootte": 100, "beweging": "eigen", "x": 0, "y": 0, "snelheid": 70,
                     "muziek": False, "versie": 0}
        self.via_computer = False
        self.presets = [{"naam": name, "stappen": steps} for name, steps in preset_steps().items()]
        self.beat = {"bpm": 120.0, "nul": time.monotonic(), "tellen": 8, "willekeurig": True}
        self.music = {"op": 0.0}
        self.running = None          # {"nul", "basis"} van de lopende show, voor de streep op de tijdlijn
        saved = read_json(EXIT_FILE, {}).get("manier")
        if saved in EXIT_WAYS:
            exit_way["manier"] = saved
        self.last_seen = time.monotonic()
        self.closing = None
        self.window = 0
        self.windows = {}                       # open vensters: nummer -> laatst gezien
        self.guard = threading.RLock()          # de show en de opdracht aan de laser horen bij elkaar
        self.token, self.free_port = None, lambda: None
        self.done = threading.Event()
        self.pages = make_pages()
        if own := ild_page():
            self.pages["ILD-set"] = own
        self.messages, self.orders, self.evening = [], [], {}
        self.counter, self.window_seen, self.guests = 0, 0.0, {}
        self.phone = Phone(self)

    def report(self, text, kind):
        if kind == "klaar":
            self.done.set()
        else:
            if text != self.status["tekst"]:
                write_log(f"-- {text}")
            self.status = {"tekst": text, "soort": kind}

    # gegevens
    def do_start(self, _):
        write_log(f"-- venster geopend ({process_age():.1f} s na het klikken)" if self.window < 2 else "-- venster ververst")
        pages = {name: steps for name, steps in self.pages.items()}
        shows = self.show_names()
        current = read_json(OWN_SHOW, {"stappen": [], "muziek": None})
        if isinstance(current, list):
            current = {"stappen": current, "muziek": None}
        music = current.get("muziek")
        if music and "naam" not in music:        # muziek uit de vorige versie opnieuw kiezen
            current["muziek"] = None
        return {"paginas": pages, "raster": read_json(OWN_GRID, []), "show": current, "shows": shows,
                "namen": {**default_names(), **read_json(NAMES, {})}, "reeksen": list(choreo.SEQUENCES),
                "strobes": sorted(STROBES), "overgang": exit_way["manier"],
                "taal": "nl" if read_json(LANGUAGE_FILE, {}).get("taal") == "nl" else "en", "sjablonen": list(SHOWS),
                "bewegingen": list(MOTIONS), "kleuren": list(COLORS), "extra": self.presets, "figuurnamen": FIGURE_NAMES,
                "avond": read_json(EVENING_FILE, {}), "reeksbeeld": {n: [choreo.scenes(n)[0].group, choreo.scenes(n)[0].picture] for n in choreo.SEQUENCES},
                "iconen": self.pages["Icoontjes"],
                "vormen": [icon_step(n, s) for n, s in SHAPES.items()], "live": self.live,
                "fotos": sorted(int(p.stem.split("_")[1]) for p in (EXTRA / "native").glob("animation_*.webp"))}

    def do_punten(self, data):
        """Lijnen van teksten, voor de voorbeelden."""
        return {"punten": [step_cue(s, 0).points for s in data["stappen"][:200]]}

    def do_tekst(self, data):
        tempo, color = float(data.get("tempo", 1)), data["kleur"]
        if data.get("scroll"):
            pieces = split_text(data["tekst"], lambda s: len(scroll_a0(s, color)) // 2 <= MAX_SCROLL_BYTES)
            speed = int(data["snelheid"])
            return {"stappen": [{"soort": "scroll", "tekst": p, "kleur": color, "snelheid": speed,
                                 "seconden": round((5 + 0.45 * len(p)) * tempo * 50 / max(15, speed), 1)}
                                for p in pieces]}
        if color == "regenboog":
            raise ValueError("Regenboog werkt alleen bij scrollen.")
        height = int(data["hoogte"])
        return {"stappen": [text_step(p, reading_time(p, tempo), color, height, data["beweging"])
                            for p in split_text(data["tekst"], lambda s: fits_card(s, height))]}

    def do_karaoke(self, data):
        """Verdeelt regels met tijden over beelden die op tijd te versturen zijn."""
        colors = [c for c in COLORS if c != "blauw"]
        blocks = []
        for number, line in enumerate(data["regels"][:2000]):
            text = sing_text(line["tekst"], data.get("hoofdletters"))
            if not text:
                continue
            start = float(line["t"])
            length = max(0.6, min(float(line["einde"]) - start, 3 + 0.25 * len(text)))
            cards = fit_line(text, length)
            words = [(float(t), sing_text(w, False)) for t, w in line.get("woorden") or []]
            moments = spread_cards(cards, start, length, [w for w in words if w[1]])
            color = colors[number % len(colors)] if data.get("kleuren") else data["kleur"]
            for (card, points, coarse), begin, end in zip(cards, moments, [*moments[1:], start + length]):
                block = {**text_step(card, 1, color), "t": begin, "einde": end, "nodig": card_need(points)}
                if coarse:
                    block["grof"] = True
                blocks.append(block)
        if not blocks:
            raise ValueError("In dit bestand staat geen tekst die de laser kan tekenen.")
        blocks.sort(key=lambda b: b["t"])
        return {"verschoven": round(make_room(blocks), 1), "blokken": blocks}

    def do_svg(self, data):
        path = ROOT / "tijdelijk.svg"
        path.write_text(data["svg"], encoding="utf-8")
        try:
            points = art.svg_points(str(path), COLORS[data["kleur"]])
        except Exception as error:
            raise ValueError(f"Deze SVG lukt niet: {error}") from None
        finally:
            path.unlink(missing_ok=True)
        xs, ys = [p[0] for p in points], [p[1] for p in points]
        zoom = 600 / (max(max(xs) - min(xs), max(ys) - min(ys)) or 1)
        middle = (min(xs) + max(xs)) / 2, (min(ys) + max(ys)) / 2
        return {"lijnen": [[c, [[(x - middle[0]) * zoom, (y - middle[1]) * zoom] for x, y in line]]
                           for c, line in points_to_strokes(points)]}

    def do_tekening(self, data):
        points = drawing_points([(int(c), [(float(x), float(y)) for x, y in line]) for c, line in data["lijnen"]])
        limit = art.PROJECTOR_LIMIT
        points = [[max(-limit, min(limit, x)), max(-limit, min(limit, y)), c, f] for x, y, c, f in points]
        return {"stap": {"soort": "tekening", "naam": str(data.get("naam") or "eigen tekening"), "punten": points,
                         "kanalen": {str(k): v for k, v in MOTIONS[data["beweging"]].items()}, "seconden": 5}}

    # bewaren
    def do_bewaar(self, data):
        if data["stappen"]:
            check_steps(data["stappen"])
        write_json(OWN_SHOW, {"stappen": data["stappen"], "muziek": data.get("muziek"),
                              "naam": data.get("naam"), "vuil": bool(data.get("vuil"))})

    def do_bewaar_als(self, data):
        check_steps(data["stappen"])
        name = safe_name(data["naam"])
        if name in SHOWS:
            raise ValueError("Deze naam is van een aftelshow. Kies een andere naam.")
        path = SHOW_DIR / f"{name}.json"
        if path.exists() and not data.get("vervang"):
            return {"bestaat": name}
        write_json(path, {"stappen": data["stappen"], "muziek": data.get("muziek")})
        return {"naam": name, "shows": self.show_names()}

    def do_verwijder_show(self, data):
        """Verplaatst een show naar de map prullenbak, zodat een vergissing te herstellen is."""
        name = safe_name(data["naam"])
        path, bin_dir = SHOW_DIR / f"{name}.json", SHOW_DIR / "prullenbak"
        if path.exists():
            bin_dir.mkdir(parents=True, exist_ok=True)
            path.replace(bin_dir / f"{name} {time.strftime('%Y%m%d-%H%M%S')}.json")
        return {"shows": self.show_names()}

    @staticmethod
    def show_names():
        return sorted(p.stem for p in SHOW_DIR.glob("*.json")) if SHOW_DIR.is_dir() else []

    def do_open(self, data):
        if data["naam"] in SHOWS:
            return {"stappen": SHOWS[data["naam"]](), "muziek": None}
        show_data = read_json(SHOW_DIR / f"{safe_name(data['naam'])}.json", None)
        if not show_data:
            raise ValueError("Deze show is niet te openen.")
        check_steps(show_data["stappen"])
        return show_data

    def do_raster(self, data):
        if data["stappen"]:
            check_steps(data["stappen"])
        write_json(OWN_GRID, data["stappen"])

    def do_plaatje(self, data):
        """Webcamfoto bij een figuur: een strook van 6 beeldjes naast elkaar."""
        head, _, body = str(data["foto"]).partition(",")
        if head != "data:image/jpeg;base64" or len(body) > 2_000_000:
            raise ValueError("Deze foto is niet te bewaren.")
        key = hashlib.md5(str(data["sleutel"]).encode()).hexdigest()
        PHOTOS.mkdir(exist_ok=True)
        for old in PHOTOS.glob(f"{key}-*.jpg"):
            old.unlink()
        name = f"{key}-{int(time.time())}"
        (PHOTOS / f"{name}.jpg").write_bytes(base64.b64decode(body))
        return {"cam": name}

    def do_onderzoek(self, data):
        """Toont een ingebouwd figuur stil en iets verkleind, of bewaart de webcamfoto ervan. Zonder keuze: de lijst."""
        if "groep" not in data:
            order = ("lines", "arcs", "christmas", "animation_b", "animation_a", "bright_dots")
            return {"lijst": [[g, n] for g in order for n in range(GROUP_COUNTS[g]) if addressable(g, n)]}
        group, number = str(data["groep"]), int(data["nummer"])
        if group not in GROUP_COUNTS or not addressable(group, number):
            raise ValueError("Dit figuur bestaat niet.")
        if "foto" in data:
            head, _, body = str(data["foto"]).partition(",")
            if head != "data:image/jpeg;base64" or len(body) > 2_000_000:
                raise ValueError("Deze foto is niet te bewaren.")
            folder = ROOT / "eigen_onderzoek"
            folder.mkdir(exist_ok=True)
            (folder / f"{group}_{number:03d}.jpg").write_bytes(base64.b64decode(body))
            return {}
        self.running = None
        scene = Scene(group, number, 25, {"color": OWN, "size": 40})
        self.laser.show(f"onderzoek {group} {number}", [scenes_command([scene]), enter_command()])
        return {}

    def do_namen(self, data):
        write_json(NAMES, data["namen"])

    # maat
    def do_op_maat(self, data):
        return {"stappen": on_beat(data["stappen"], float(data["bpm"]), float(data["eerste"]))}

    def do_automatisch(self, data):
        levels = Loudness(data["naam"], data["sterkte"])
        return {"stappen": beat_steps(levels, float(data["bpm"]), float(data["eerste"]))}

    def do_maat(self, data):
        bpm = float(data["bpm"])
        if not 40 <= bpm <= 220:
            raise ValueError("Kies 40 tot 220 BPM.")
        self.beat.update(bpm=bpm, tellen=max(1, int(data["tellen"])), willekeurig=bool(data["willekeurig"]))
        if data.get("nul"):
            self.beat["nul"] = time.monotonic() + float(data["nul"]) - time.time()

    # laser
    def do_live(self, data):
        self.live.update({k: data[k] for k in self.live if k in data and k != "versie"})
        self.live["versie"] += 1

    def do_taal(self, data):
        write_json(LANGUAGE_FILE, {"taal": "nl" if data["taal"] == "nl" else "en"})

    def do_verbind(self, _):
        self.running = None
        self.laser.show("verbinding", [])

    def do_zoek_laser(self, _):
        self.running = None
        self.laser.show("zoeken", lambda laser: laser.search_job())

    def do_kies_laser(self, data):
        target = {"naam": str(data["naam"])[:60], "adres": str(data["adres"])[:60]}
        self.running = None
        self.laser.show("kiezen", lambda laser: laser.choose_job(target))

    def do_overgangtest(self, _):
        self.running = None
        self.laser.show("overgangtest", lambda laser: laser.exit_test())

    def do_overgang(self, data):
        way = int(data["manier"])
        if way not in EXIT_WAYS:
            raise ValueError("Onbekende manier.")
        exit_way["manier"] = way
        write_json(EXIT_FILE, exit_way)

    def do_toon(self, data):
        self.running = None
        step = data["stap"]
        if data.get("live"):
            cue = live_cue(step, self.live)
        else:
            cue = step_cue(step, 0)
        label = str(data.get("naam") or step_label(step))
        if step["soort"] == "reeks" and data.get("live") and self.via_computer:
            scenes = cue.program_scenes
            self.laser.show(label, lambda laser: laser.film(scenes, label))
            return
        commands = cue_commands(cue)
        if step["soort"] == "effect" and data.get("opnieuw"):
            # Een lopende laseranimatie neemt een nieuw tempo of formaat pas over als hij opnieuw begint.
            commands = [*bridge(), *commands]
        self.laser.show(label, commands)

    def do_via_computer(self, data):
        self.via_computer = bool(data["aan"])

    def do_uit(self, _):
        self.running = None
        self.laser.off()

    def do_donker(self, _):
        self.running = None
        self.laser.show("donker", cue_commands(show.blackout(0)))

    def do_auto(self, data):
        steps = [s for s in data["stappen"] if s.get("naam") not in STROBES]
        if not steps:
            raise ValueError("Deze pagina is leeg.")
        steps_to_cues(steps)
        self.running = None
        self.laser.show("op de maat", lambda laser: laser.auto(steps, self.live, self.beat))

    def do_muziek_beeld(self, data):
        """Wat het venster nu hoort. Komt een paar keer per seconde binnen."""
        def part(name):
            value = float(data.get(name) or 0)
            return max(0.0, min(1.0, value)) if math.isfinite(value) else 0.0
        group, picture = data["figuur"]
        if group not in ("lines", "arcs", "bright_dots") or not addressable(group, int(picture)):
            raise ValueError("Dit figuur kan niet meebewegen.")
        self.music.update(bas=part("bas"), midden=part("midden"), hoog=part("hoog"), figuur=(group, int(picture)),
                          naam=str(data.get("naam", ""))[:60], bpm=max(60, min(180, float(data["bpm"]))),
                          nul=time.monotonic() + float(data["nul"]) - time.time(), kleur=int(data.get("kleur", 0)),
                          grootte=max(20, min(100, float(data.get("grootte", 100)))), zeker=bool(data.get("zeker", True)),
                          linksom=bool(data.get("linksom")), golf=bool(data.get("golf")), op=time.monotonic())

    def do_muziek_modus(self, data):
        self.do_muziek_beeld(data)
        self.running = None
        self.laser.show("live muziek", lambda laser: laser.music(self.music))

    # avondprogramma
    def do_avond(self, data):
        write_json(EVENING_FILE, {k: data[k] for k in ("lijst", "tussen", "herhaal", "berichten") if k in data})

    def do_avond_stand(self, data):
        self.evening = {k: data.get(k) for k in ("loopt", "tekst", "straks", "lijst", "nu", "volume")}

    def do_show_info(self, _):
        """Lengte en 0:00-punt van elke show, voor de afspeellijst."""
        result = {}
        for name in self.show_names():
            try:
                data = json.loads((SHOW_DIR / f"{name}.json").read_text(encoding="utf-8"))
                steps = data["stappen"]
                songs = (data.get("muziek") or {}).get("nummers") or []
                zero = next((i for i, s in enumerate(steps) if s.get("middernacht")), None)
                result[name] = {"duur": max(sum(s["seconden"] for s in steps), *[s["t"] + (s.get("duur") or 0) for s in songs], 0),
                                "nul": None if zero is None else sum(s["seconden"] for s in steps[:zero])}
            except (OSError, ValueError, KeyError, TypeError):
                continue
        for name, build in SHOWS.items():
            steps = build()
            zero = next((i for i, s in enumerate(steps) if s.get("middernacht")), None)
            result[name] = {"duur": sum(s["seconden"] for s in steps),
                            "nul": None if zero is None else sum(s["seconden"] for s in steps[:zero])}
        return {"shows": result}

    def do_tussen(self, data):
        self.running = None
        once = bool(data.get("eenmalig"))
        messages = self.messages if data.get("berichten", True) else []
        self.laser.show("tussendoor", lambda laser: laser.between(messages, once))

    # berichten van gasten
    def add_message(self, text, name="", color=None, approved=False):
        with self.guard:
            self.counter += 1
            message = {"id": self.counter, "tekst": text, "naam": name, "kleur": color if color in COLORS else random.choice(["geel", "groen", "cyaan", "paars"]),
                       "status": "goed" if approved else "nieuw", "tijd": time.time()}
            self.messages.append(message)
            if len(self.messages) > 300:
                self.messages[:] = self.messages[-200:]
        return message

    def do_bericht(self, data):
        """Een bericht toevoegen, goedkeuren, weigeren of nog een keer tonen."""
        if data.get("tekst"):
            text = message_text(data["tekst"], 80)
            if not text:
                raise ValueError("Typ eerst een tekst.")
            self.add_message(text, color=data.get("kleur"), approved=True)
            return
        message = next((m for m in self.messages if m["id"] == data.get("id")), None)
        if message is None:
            return
        if data["actie"] == "weg":
            with self.guard:
                self.messages.remove(message)
        elif message["status"] != "nu":
            message["status"] = "goed"

    def guest_message(self, data, sender):
        if not self.phone.guests_open:
            raise ValueError("dicht")
        text, name, now = message_text(data.get("tekst", ""), 40), message_text(data.get("naam", ""), 15), time.monotonic()
        if not text:
            raise ValueError("leeg")
        with self.guard:
            if now - self.guests.get(sender, -99) < 10:
                raise ValueError("wacht")
            if sum(m["status"] == "nieuw" for m in self.messages) >= 40:
                raise ValueError("vol")
            self.guests[sender] = now
        self.add_message(text, name)
        return {"goed": True}

    # telefoon
    def do_telefoon(self, data):
        if "adres" in data and data["adres"] in lan_addresses():
            self.phone.address = data["adres"]
        if "open" in data:
            self.phone.guests_open = bool(data["open"])
        if data.get("nieuw"):
            self.phone.key, self.phone.guest_key = secrets.token_urlsafe(12), secrets.token_urlsafe(6)
        if data.get("firewall") in ("toestaan", "weghalen"):
            change_firewall(data["firewall"] == "weghalen")
        elif data.get("aan") and firewall_open() is False:
            change_firewall()                    # voor het starten, dan komt Windows niet nog een keer met een eigen vraag
        if "aan" in data:
            self.phone.start() if data["aan"] else self.phone.stop()
        elif data:
            self.phone.save()
        return self.phone.info()

    def phone_state(self):
        return {**self.status, "aan": self.laser.is_on, "verbonden": self.laser.client is not None and not self.laser.lost,
                "niveau": self.laser.signal()["niveau"], "avond": self.evening, "open": self.phone.guests_open,
                "venster": time.monotonic() - self.window_seen < 5, "shows": self.show_names(),
                "berichten": [m for m in self.messages if m["status"] in ("nieuw", "goed", "nu")][-40:]}

    def phone_command(self, data):
        """Laser uit gaat rechtstreeks. De rest doet het venster op de computer, want daar speelt de muziek."""
        what = data["wat"]
        if what == "uit":
            self.running = None
            self.laser.off()
        elif what == "bericht":
            self.do_bericht({k: data[k] for k in ("tekst", "kleur", "id", "actie") if k in data})
            if data.get("tekst"):
                self.order({"wat": "berichtnu"})
        elif what == "open":
            self.do_telefoon({"open": bool(data["aan"])})
        elif what in ("start", "pauze", "volgende", "donker", "figuren"):
            self.order({"wat": what})
        elif what == "speel":
            self.order({"wat": what, "i": int(data["i"])})
        elif what == "volume":
            self.order({"wat": what, "v": max(0, min(100, int(data["v"])))})
        else:
            raise ValueError("onbekend")

    def order(self, order):
        if time.monotonic() - self.window_seen > 5:
            raise ValueError("venster")
        with self.guard:
            self.orders = [*self.orders[-20:], order]

    def do_meet_bereik(self, _):
        self.running = None
        self.laser.show("bereik", lambda laser: laser.measure_job())

    def do_formaat(self, data):
        """Werkt meteen, ook tijdens een show."""
        self.laser.want_size = max(10, min(100, int(data["formaat"])))
        if self.laser.client is None:
            self.laser.show("verbinding", [])

    def launch(self, title, cues, ready, midnight, seek, end, repeat=0, party=0, place=None):
        kept = {id(c) for c in ready}
        dropped = [c.label for c in cues if id(c) not in kept and c.kind != show.BLACKOUT]
        running = {"nul": midnight, "basis": seek - cues[0].at, "begin": midnight + ready[0].at, "seek": seek,
                   "einde": midnight + end, "herhaal": repeat, **(place or {})}
        with self.guard:
            self.running = running
            self.laser.show(title, lambda laser: laser.play(ready, midnight, title, party, repeat=repeat, end=end))
        return {"show": running, "vervallen": dropped}

    def do_speel(self, data):
        check_steps(data["stappen"])
        steps, seek = cut_show(data["stappen"], float(data.get("vanaf", 0)))
        cues = steps_to_cues(steps)
        ready = prepare_cues(cues)
        end = cues[-1].at + steps[-1]["seconden"]
        ahead = max(0.0, min(3.0, float(data.get("aanloop") or 0)))       # een trage speaker krijgt de muziek eerder
        midnight = time.time() + 0.15 + ahead - cues[0].at      # muziek start meteen, het eerste beeld volgt zo snel het kan
        repeat = sum(s["seconden"] for s in steps) if data.get("herhalen") else 0
        return self.launch(data.get("titel", "Show"), cues, ready, midnight, seek, end, repeat)

    def do_middernacht(self, data):
        """oefenen: getal = alleen dat stuk (zoals -15), 'alles' = hele show nu, niets = echt om middernacht."""
        steps, practice = check_steps(data["stappen"]), data.get("oefenen")
        zero = float(data["nul"]) if data.get("nul") is not None else None      # plek op de tijdlijn waar het 0:00 is
        if zero is None and not any(s.get("middernacht") for s in steps):
            raise ValueError("Kies eerst welk blok om 0:00 begint: klik het blok aan en dan op 'Begint om 0:00'.")
        if zero is not None and not 0 <= zero <= sum(s["seconden"] for s in steps):
            raise ValueError("Het punt 0:00 ligt buiten je show.")
        cues = steps_to_cues(steps, zero)
        first = float(practice) if practice not in (None, "alles") else None
        ready = prepare_cues(cues, first)
        if not ready:
            raise ValueError("Deze show heeft niets in dat stuk.")
        begin = cues[0].at if first is None else max(cues[0].at, first)
        if practice is None:
            midnight = float(data["tijd"])
            if midnight < time.time() + 1:
                raise ValueError("Dat moment is al voorbij. Kies een latere tijd.")
        else:
            midnight = time.time() - ready[0].send_start + 5
        party = 15 if data.get("feest") and practice is None else 0
        cues = [c for c in cues if first is None or c.at >= first]
        whole = steps_to_cues(steps, zero)
        return self.launch("Aftelshow", cues, ready, midnight, 0, whole[-1].at + steps[-1]["seconden"], party=party,
                           place={"basis": -whole[0].at, "seek": begin - whole[0].at, "begin": midnight + begin})

    def do_controle(self, data):
        """Welke beelden niet op tijd te versturen zijn, met hun plek op de tijdlijn en wat ze tekortkomen."""
        if not data["stappen"]:
            return {"tekort": []}
        cues = steps_to_cues(check_steps(data["stappen"]), 0)
        kept = {id(c) for c in prepare_cues(cues)}
        return {"tekort": [{"t": round(c.at, 3), "nodig": round(c.short[0] + 0.05, 1), "wie": c.short[1]}
                           for c in cues if id(c) not in kept and c.kind != show.BLACKOUT]}

    def do_in_laser(self, data):
        scenes, skipped = laser_scenes(data["stappen"])
        if data.get("doen"):
            self.running = None
            self.laser.show("programma in de laser", [scenes_command(scenes), enter_command()])
        return {"beelden": len(scenes), "overgeslagen": len(skipped)}

    def state(self):
        with self.guard:
            self.forget_finished()
        return self.report_state()

    def forget_finished(self):
        if self.running and self.laser.idle():
            self.running = None

    def report_state(self):
        return {**self.status, "aan": self.laser.is_on, "verbonden": self.laser.client is not None and not self.laser.lost,
                "laser": {"naam": self.laser.name, "adres": self.laser.connected_to, "gevonden": self.laser.found,
                          "ooit": self.laser.ever},
                "formaat": self.laser.size, "loopt": self.laser.in_show, "show": self.running, "nu": time.time(),
                "bpm": self.beat["bpm"], "signaal": self.laser.signal(), "muziek": self.laser.musical, "sluit": self.closing is not None,
                "bouw": BUILD, "tussen": self.laser.filling, "accu": on_battery(), "telefoon": self.phone.server is not None, "bezoek": self.phone.visited,
                "berichten": self.messages[-60:]}

    # afsluiten
    def do_dicht(self, data):
        """Het venster ging dicht. Komt er binnen 4 seconden niets meer binnen, dan sluiten we af."""
        now = time.monotonic()
        self.windows.pop(str(data.get("venster")), None)
        self.windows = {k: seen for k, seen in list(self.windows.items()) if now - seen < 120}
        if self.windows:
            return                           # ververst, of er is nog een ander venster open
        self.closing = time.monotonic() + 4
        self.closed_at = time.monotonic()

    def do_stop(self, _):
        self.closing = 0

    def watch(self):
        """Wacht op afsluiten, en zet de laser uit als het venster verdwenen is."""
        warned = awake = False
        while True:
            time.sleep(0.25)
            wanted = self.phone.server is not None
            if wanted != awake:                         # anders is de laptop niet te bereiken met de telefoon
                awake = wanted
                if sys.platform == "win32":             # alleen de computer, het scherm mag wel uit
                    ctypes.windll.kernel32.SetThreadExecutionState(0x80000001 if awake else 0x80000000)
            now = time.monotonic()
            if self.closing is not None and now >= self.closing:
                self.laser.close()
                self.free_port()                        # een nieuwe start hoeft hier niet op te wachten
                until = time.monotonic() + 25
                while time.monotonic() < until and not self.done.wait(0.25):
                    if self.token and read_json(WINDOW_FILE, {}).get("sleutel", self.token) != self.token:
                        write_log("   een nieuw venster neemt het over")
                        break
                return
            gone = now - self.last_seen > 150
            if gone and not warned and self.laser.is_on and not self.laser.in_show:
                self.laser.off()
            warned = gone


def make_handler(control, token):
    picture = {"reeks": (re.compile(r"[a-z_]+"), lambda n: ROOT / "docs" / "library" / f"seq-{n}.png"),
               "figuur": (re.compile(r"W(Line|Arc|Bright|AnimA|AnimB)_\d{3}"), lambda n: (THUMBS if THUMBS.is_dir() else EXTRA / "builtin") / f"{n}.png"),
               "cam": (re.compile(r"[0-9a-f]{32}-\d+"), lambda n: PHOTOS / f"{n}.jpg"),
               "foto": (re.compile(r"\d{1,3}"), lambda n: EXTRA / "native" / f"animation_{int(n):03d}.webp")}

    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *_args):
            pass

        def reply(self, body, kind="application/json", status=200, cache=False):
            if not isinstance(body, bytes):
                body = json.dumps(body).encode()
            self.send_response(status)
            self.send_header("Content-Type", kind)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "max-age=3600" if cache else "no-store")
            self.send_header("X-Content-Type-Options", "nosniff")
            self.end_headers()
            self.wfile.write(body)

        def allowed(self, query):
            """Alleen ons eigen venster kent de sleutel; andere websites komen er niet in."""
            given = self.headers.get("X-Sleutel") or query.get("s", [""])[0]
            return secrets.compare_digest(given.encode(), token.encode())

        def do_GET(self):
            url = urlsplit(self.path)
            if not self.allowed(parse_qs(url.query)):
                return self.reply({"fout": "geen toegang"}, status=403)
            control.last_seen = time.monotonic()
            if url.path == "/":
                control.closing = None
                control.window += 1
                control.windows[str(control.window)] = time.monotonic()
                return self.reply(PAGE.replace("@@VENSTER@@", str(control.window)).encode(), "text/html; charset=utf-8")
            if url.path == "/lucide":
                path = ROOT / "lucide_iconen.json"
                return self.reply(path.read_bytes() if path.is_file() else {}, cache=path.is_file())
            if url.path == "/stand":
                control.window_seen = time.monotonic()
                number = parse_qs(url.query).get("v", [""])[0]
                if number.isdigit():
                    control.windows[number] = time.monotonic()
                if control.closing is not None and time.monotonic() > control.closed_at + 1:
                    control.closing = None       # het venster was alleen ververst
                with control.guard:
                    orders, control.orders = control.orders, []
                return self.reply({**control.state(), "opdrachten": orders})
            parts = [unquote(p) for p in url.path.strip("/").split("/")]
            if len(parts) == 2 and parts[0] in picture and picture[parts[0]][0].fullmatch(parts[1]):
                path = picture[parts[0]][1](parts[1])
                if path.is_file():
                    return self.reply(path.read_bytes(), f"image/{path.suffix[1:].replace('jpg', 'jpeg')}", cache=True)
            if len(parts) == 2 and parts[0] == "muziek":
                path = SHOW_DIR / "muziek" / safe_name(parts[1])
                if path.is_file():
                    return self.reply(path.read_bytes(), "application/octet-stream")
            return self.reply({"fout": "niet gevonden"}, status=404)

        def do_POST(self):
            url = urlsplit(self.path)
            size = int(self.headers.get("Content-Length") or 0)
            if not self.allowed(parse_qs(url.query)) or size > MAX_BUNDLE:
                self.close_connection = True
                return self.reply({"fout": "geen toegang"}, status=403)
            body = self.rfile.read(size)
            control.last_seen = time.monotonic()
            try:
                if url.path.startswith("/muziek/"):
                    name = safe_name(unquote(url.path[8:]))
                    name = store_music(name, body)
                    return self.reply({"naam": name})
                if url.path.startswith("/importeer/"):
                    name = unpack_show(body, unquote(url.path[11:]))
                    return self.reply({"naam": name, "shows": control.show_names()})
                data = json.loads(body or b"{}")
                if url.path == "/exporteer":
                    if not data.get("stappen"):
                        data = {**control.do_open(data), "naam": data["naam"]}
                    return self.reply(pack_show(data), "application/octet-stream")
                action = getattr(control, "do_" + url.path.strip("/"), None)
                if action is None:
                    return self.reply({"fout": "onbekende opdracht"}, status=404)
                return self.reply(action(data) or {})
            except (ValueError, show.ShowError) as error:
                return self.reply({"fout": str(error)})
            except ConnectionError:
                raise                                   # het venster is al weg
            except Exception as error:                  # altijd antwoorden, anders lijkt het programma weg
                return self.reply({"fout": f"Er ging iets mis ({type(error).__name__}: {error})."})
    return Handler


# ---------------------------------------------------------------- QR-code

def qr_code(text):
    """QR-code als lijst regels met 0 en 1. Bytes, foutcorrectie M, versie 1 tot 10."""
    data = text.encode()
    spec = {1: (10, [16]), 2: (16, [28]), 3: (26, [44]), 4: (18, [32] * 2), 5: (24, [43] * 2), 6: (16, [27] * 4),
            7: (18, [31] * 4), 8: (22, [38] * 2 + [39] * 2), 9: (22, [36] * 3 + [37] * 2), 10: (26, [43] * 4 + [44])}
    version = next((v for v, (_, blocks) in spec.items() if len(data) + (3 if v > 9 else 2) <= sum(blocks)), None)
    if version is None:
        raise ValueError("te lang voor een QR-code")
    extra, blocks = spec[version]
    bits = "0100" + format(len(data), "016b" if version > 9 else "08b") + "".join(format(b, "08b") for b in data)
    room = sum(blocks) * 8
    bits += "0" * min(4, room - len(bits))
    bits += "0" * (-len(bits) % 8)
    words = [int(bits[i:i + 8], 2) for i in range(0, len(bits), 8)]
    words += [(0xEC, 0x11)[i % 2] for i in range(sum(blocks) - len(words))]
    exp, log, x = [0] * 512, [0] * 256, 1
    for i in range(255):
        exp[i] = exp[i + 255] = x
        log[x] = i
        x = x << 1 ^ (0x11D if x & 128 else 0)
    generator = [1]
    for i in range(extra):
        generator = [a ^ b for a, b in zip(generator + [0], [0] + [exp[log[g] + i] if g else 0 for g in generator])]
    parts, checks, at = [], [], 0
    for size in blocks:
        part = words[at:at + size]
        at += size
        rest = part + [0] * extra
        for i in range(size):
            if rest[i]:
                factor = log[rest[i]]
                for j, g in enumerate(generator):
                    rest[i + j] ^= exp[log[g] + factor] if g else 0
        parts.append(part)
        checks.append(rest[size:])
    stream = [p[i] for i in range(max(blocks)) for p in parts if i < len(p)] + [c[i] for i in range(extra) for c in checks]
    stream = "".join(format(b, "08b") for b in stream)
    n = 17 + 4 * version
    grid = [[None] * n for _ in range(n)]

    def put(row, col, value):
        if 0 <= row < n and 0 <= col < n:
            grid[row][col] = value
    for row, col in ((0, 0), (0, n - 7), (n - 7, 0)):
        for r in range(-1, 8):
            for c in range(-1, 8):
                put(row + r, col + c, int(0 <= r < 7 and 0 <= c < 7 and (r in (0, 6) or c in (0, 6) or (2 <= r <= 4 and 2 <= c <= 4))))
    places = {1: [], 2: [6, 18], 3: [6, 22], 4: [6, 26], 5: [6, 30], 6: [6, 34], 7: [6, 22, 38], 8: [6, 24, 42],
              9: [6, 26, 46], 10: [6, 28, 50]}[version]
    for row in places:
        for col in places:
            if grid[row][col] is None:
                for r in range(-2, 3):
                    for c in range(-2, 3):
                        grid[row + r][col + c] = int(max(abs(r), abs(c)) != 1)
    for i in range(8, n - 8):
        grid[6][i] = grid[i][6] = 1 - i % 2
    grid[n - 8][8] = 1
    if version >= 7:
        rest = version << 12
        for i in range(17, 11, -1):
            if rest >> i & 1:
                rest ^= 0x1F25 << (i - 12)
        for i in range(18):
            grid[i // 3][n - 11 + i % 3] = grid[n - 11 + i % 3][i // 3] = (version << 12 | rest) >> i & 1
    spots = [(8, i) for i in (0, 1, 2, 3, 4, 5, 7, 8)] + [(i, 8) for i in (7, 5, 4, 3, 2, 1, 0)]
    other = [(n - 1 - i, 8) for i in range(7)] + [(8, n - 8 + i) for i in range(8)]
    for row, col in spots + other:
        grid[row][col] = 0
    free, up, col = [], True, n - 1
    while col > 0:
        if col == 6:
            col -= 1
        for row in (range(n - 1, -1, -1) if up else range(n)):
            free += [(row, c) for c in (col, col - 1) if grid[row][c] is None]
        up, col = not up, col - 2
    masks = [lambda r, c: (r + c) % 2, lambda r, c: r % 2, lambda r, c: c % 3, lambda r, c: (r + c) % 3,
             lambda r, c: (r // 2 + c // 3) % 2, lambda r, c: r * c % 2 + r * c % 3, lambda r, c: (r * c % 2 + r * c % 3) % 2,
             lambda r, c: ((r + c) % 2 + r * c % 3) % 2]
    best = None
    for number, mask in enumerate(masks):
        trial = [list(row) for row in grid]
        for i, (row, col) in enumerate(free):
            trial[row][col] = (int(stream[i]) if i < len(stream) else 0) ^ (mask(row, col) == 0)
        rest = number << 10                              # niveau M is 00
        for i in range(14, 9, -1):
            if rest >> i & 1:
                rest ^= 0x537 << (i - 10)
        code = (number << 10 | rest) ^ 0x5412
        for i in range(15):
            bit = code >> (14 - i) & 1
            for row, col in (spots[i], other[i]):
                trial[row][col] = bit
        lines = ["".join(map(str, row)) for row in trial]
        lines += ["".join(col) for col in zip(*lines)]
        score = sum(len(m[0]) - 2 for line in lines for m in re.finditer(r"0{5,}|1{5,}", line))
        score += 40 * sum(line.count("10111010000") + line.count("00001011101") for line in lines)
        score += 3 * sum(trial[r][c] == trial[r][c + 1] == trial[r + 1][c] == trial[r + 1][c + 1] for r in range(n - 1) for c in range(n - 1))
        score += 10 * int(abs(sum(map(sum, trial)) * 20 / n / n - 10))
        if best is None or score < best[0]:
            best = score, lines[:n]
    return best[1]


# ---------------------------------------------------------------- telefoon en gasten

PHONE_FILE = ROOT / "eigen_telefoon.json"
EVENING_FILE = ROOT / "eigen_avond.json"
PHONE_PORT = 48766


def lan_addresses():
    """Adressen van deze computer op het eigen netwerk, het meest waarschijnlijke eerst."""
    found = []
    for target in ("192.168.1.1", "10.255.255.255", "172.31.255.255", "8.8.8.8"):
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as probe:      # dit verstuurt niets
            try:
                probe.connect((target, 9))
                found.append(probe.getsockname()[0])
            except OSError:
                pass
    try:
        found += socket.gethostbyname_ex(socket.gethostname())[2]
    except OSError:
        pass
    private = [a for a in dict.fromkeys(found) if ipaddress.ip_address(a).is_private and not a.startswith(("127.", "169.254."))]
    return sorted(private, key=lambda a: (not a.startswith("192.168."), not a.startswith("10."), private.index(a)))


FIREWALL_RULE = "Laser Control telefoon"


def firewall_open():
    """Laat Windows telefoons door naar onze poort? None als dit geen Windows is of als het niet te zien is."""
    if sys.platform != "win32":
        return None
    try:
        return subprocess.run(["netsh", "advfirewall", "firewall", "show", "rule", f"name={FIREWALL_RULE}"], capture_output=True,
                              timeout=10, creationflags=0x08000000).returncode == 0
    except (OSError, subprocess.SubprocessError):
        return None


def firewall_script(remove=False):
    """PowerShell voor de firewall: alleen onze poort, en alleen voor apparaten op het eigen netwerk.

    Een oude blokkade van Python (na Annuleren in de melding van Windows) gaat voor op toestemming en moet dus weg.
    """
    old = f"Remove-NetFirewallRule -DisplayName '{FIREWALL_RULE}' -ErrorAction SilentlyContinue"
    if remove:
        return old
    folder = Path(getattr(sys, "_base_executable", None) or sys.executable).parent
    programs = {str(p) for base in (folder, Path(sys.executable).parent) for p in (base / "python.exe", base / "pythonw.exe")}
    names = ",".join("'" + p.replace("'", "''") + "'" for p in sorted(programs))
    return (f"foreach ($p in @({names})) {{ Get-NetFirewallApplicationFilter -Program $p -ErrorAction SilentlyContinue | "
            "Get-NetFirewallRule | Where-Object { $_.Direction -eq 'Inbound' -and $_.Action -eq 'Block' } | Remove-NetFirewallRule }; "
            f"{old}; New-NetFirewallRule -DisplayName '{FIREWALL_RULE}' -Direction Inbound -Action Allow -Protocol TCP "
            f"-LocalPort {PHONE_PORT} -RemoteAddress LocalSubnet -Profile Any")


def change_firewall(remove=False):
    """Vraagt via het Ja/Nee-venster van Windows om toestemming. Geeft terug of het gelukt is."""
    if sys.platform != "win32":
        return False
    arguments = f'-NoProfile -WindowStyle Hidden -Command "{firewall_script(remove)}"'
    shell = ctypes.WinDLL("shell32")
    shell.ShellExecuteW.restype = ctypes.c_void_p
    if (shell.ShellExecuteW(None, "runas", "powershell.exe", arguments, None, 0) or 0) <= 32:
        write_log("-- firewall: geen toestemming gegeven")
        return False
    until = time.monotonic() + 30
    while time.monotonic() < until:
        if firewall_open() is (not remove):
            write_log("-- firewall: " + ("regel verwijderd" if remove else "telefoons op het eigen netwerk toegestaan"))
            return True
        time.sleep(0.7)
    write_log("-- firewall: aanpassen is niet gelukt")
    return False


class Phone:
    """Een tweede, kleine server voor telefoons in huis. Staat alleen aan als je dat zelf wilt."""

    def __init__(self, control):
        self.control, self.server = control, None
        saved = read_json(PHONE_FILE, {})
        self.key = saved.get("sleutel") or secrets.token_urlsafe(12)
        self.guest_key = saved.get("gasten") or secrets.token_urlsafe(6)
        self.guests_open = bool(saved.get("open", True))
        self.address = saved.get("adres")
        self.wanted = bool(saved.get("aan"))
        self.seen = 0
        self.visited = False           # is er al eens een telefoon binnengekomen?

    def save(self):
        write_json(PHONE_FILE, {"sleutel": self.key, "gasten": self.guest_key, "open": self.guests_open,
                                "adres": self.address, "aan": self.server is not None})

    def start(self):
        if self.server is None:
            try:
                self.server = Server(("0.0.0.0", PHONE_PORT), make_phone_handler(self))
            except OSError as error:
                raise ValueError("De telefoonkoppeling kan niet starten. Sluit een ander venster van dit programma.") from error
            threading.Thread(target=self.server.serve_forever, daemon=True).start()
            write_log("-- telefoonkoppeling aan")
        self.save()

    def stop(self):
        server, self.server = self.server, None
        if server:
            server.shutdown()
            server.server_close()
            write_log("-- telefoonkoppeling uit")
        self.save()

    def info(self):
        addresses = lan_addresses()
        address = self.address if self.address in addresses else (addresses or [None])[0]
        if self.server is None or address is None:
            return {"aan": self.server is not None, "adressen": addresses, "firewall": firewall_open()}
        host, guest = (f"http://{address}:{PHONE_PORT}/{kind}/{key}" for kind, key in (("b", self.key), ("g", self.guest_key)))
        return {"aan": True, "adressen": addresses, "adres": address, "beheer": host, "gast": guest, "qr": qr_code(host),
                "gastqr": qr_code(guest), "open": self.guests_open, "firewall": firewall_open()}


def make_phone_handler(phone):
    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"
        timeout = 15

        def log_message(self, *_args):
            pass

        def reply(self, body, kind="application/json", status=200):
            body = body if isinstance(body, bytes) else json.dumps(body).encode()
            self.send_response(status)
            for name, value in (("Content-Type", kind), ("Content-Length", str(len(body))), ("Cache-Control", "no-store"),
                                ("X-Content-Type-Options", "nosniff"), ("Referrer-Policy", "no-referrer"),
                                ("X-Frame-Options", "DENY"), ("Connection", "close")):
                self.send_header(name, value)
            self.end_headers()
            self.wfile.write(body)
            self.close_connection = True

        def route(self):
            """Geeft (soort, rest) als de sleutel in het adres klopt."""
            parts = urlsplit(self.path).path.strip("/").split("/")
            if len(parts) >= 2 and parts[0] in ("b", "g"):
                right = phone.key if parts[0] == "b" else phone.guest_key
                if secrets.compare_digest(parts[1].encode(), right.encode()):
                    return parts[0], "/".join(parts[2:])
            return None, ""

        def do_GET(self):
            kind, rest = self.route()
            if kind and self.client_address[0] != self.connection.getsockname()[0]:
                phone.visited = True           # van een ander apparaat, dus de firewall staat open
            language = "nl" if read_json(LANGUAGE_FILE, {}).get("taal") == "nl" else "en"
            if kind and rest == "":
                page = PHONE_PAGE if kind == "b" else GUEST_PAGE
                return self.reply(page.replace("@@TAAL@@", language).encode(), "text/html; charset=utf-8")
            if kind == "b" and rest == "stand":
                phone.seen = time.monotonic()
                return self.reply(phone.control.phone_state())
            if kind == "g" and rest == "stand":
                return self.reply({"open": phone.guests_open})
            return self.reply(b"Niet gevonden / Not found", "text/plain", 404)

        def do_POST(self):
            kind, rest = self.route()
            size = int(self.headers.get("Content-Length") or 0) if (self.headers.get("Content-Length") or "0").isdigit() else 9999
            if not kind or size > 4000:
                return self.reply({"fout": "geen toegang"}, status=403)
            try:
                data = json.loads(self.rfile.read(size) or b"{}")
                if not isinstance(data, dict):
                    raise ValueError("ongeldig bericht")
                if kind == "g" and rest == "stuur":
                    return self.reply(phone.control.guest_message(data, self.client_address[0]))
                if kind == "b" and rest == "doe":
                    return self.reply(phone.control.phone_command(data) or {})
                return self.reply({"fout": "onbekend"}, status=404)
            except (ValueError, TypeError, KeyError, AttributeError, show.ShowError) as error:
                return self.reply({"fout": str(error)})
    return Handler


def message_text(text, limit):
    """Tekst van een gast: alles wat de laser niet kan tekenen valt weg, zoals emoji."""
    text = unicodedata.normalize("NFKD", str(text).replace("\u2019", "'").replace("\u2026", "..."))
    return " ".join("".join(c for c in text if " " <= c <= "~" or c.isspace()).split())[:limit].strip()


class Server(ThreadingHTTPServer):
    allow_reuse_address = sys.platform != "win32"      # op Windows zou dat twee programma's tegelijk toestaan
    daemon_threads = True


def open_window(url):
    """Als los app-venster in Edge of Chrome, anders als tabblad in de gewone browser."""
    if sys.platform == "win32":
        folders = [os.environ.get(k, "") for k in ("ProgramFiles(x86)", "ProgramFiles", "LocalAppData")]
        for program in (r"Microsoft\Edge\Application\msedge.exe", r"Google\Chrome\Application\chrome.exe"):
            for folder in folders:
                if folder and os.path.isfile(os.path.join(folder, program)):
                    subprocess.Popen([os.path.join(folder, program), f"--app={url}", "--start-maximized"])
                    return
    webbrowser.open(url)


def tell(text):
    """Een melding die je ook ziet als het programma zonder zwart venster start."""
    write_log(f"-- {text}")
    if sys.platform == "win32":
        ctypes.windll.user32.MessageBoxW(None, text, "Laser Control", 0x40040)
    elif sys.stderr:
        print(text, file=sys.stderr)


def process_age():
    """Seconden sinds Windows dit programma begon te starten."""
    if sys.platform != "win32":
        return time.process_time()
    try:
        times = [ctypes.c_ulonglong() for _ in range(4)]
        kernel = ctypes.WinDLL("kernel32")
        kernel.GetCurrentProcess.restype = ctypes.c_void_p
        kernel.GetProcessTimes.argtypes = [ctypes.c_void_p] + [ctypes.c_void_p] * 4
        if not kernel.GetProcessTimes(kernel.GetCurrentProcess(), *[ctypes.byref(t) for t in times]):
            return 0.0
        return max(0.0, time.time() - (times[0].value / 1e7 - 11644473600))
    except (OSError, AttributeError, ValueError):
        return 0.0


def running_window(port):
    """Adres van het programma dat al draait, of None als dat er niet is of net aan het afsluiten is."""
    other = read_json(WINDOW_FILE, {})
    if other.get("poort") != port or not other.get("sleutel"):
        return None
    try:
        link = http.client.HTTPConnection("127.0.0.1", port, timeout=3)
        link.request("GET", "/stand", headers={"X-Sleutel": other["sleutel"]})
        reply = link.getresponse()
        state = json.loads(reply.read())
        link.close()
        if reply.status == 200 and not state.get("sluit"):
            if state.get("bouw") != BUILD and not state.get("loopt"):
                write_log("-- er draait nog een andere versie: die sluiten we eerst")
                link = http.client.HTTPConnection("127.0.0.1", port, timeout=3)
                link.request("POST", "/stop", body="{}", headers={"X-Sleutel": other["sleutel"]})
                link.getresponse().read()
                link.close()
                return None
            return f"http://127.0.0.1:{port}/?s={other['sleutel']}"
    except (OSError, ValueError, http.client.HTTPException):
        pass
    return None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--address", default=None, help="bluetooth-adres; zonder dit wordt de laser gezocht")
    parser.add_argument("--poort", type=int, default=48765)
    parser.add_argument("--geen-venster", action="store_true")
    args = parser.parse_args()
    token = secrets.token_urlsafe(16)
    control = Control(args.address)
    control.token = token
    server, until = None, time.monotonic() + 30
    while server is None:
        try:
            server = Server(("127.0.0.1", args.poort), make_handler(control, token))
        except OSError:
            url = running_window(args.poort)
            if url:
                write_log("-- draaide al: venster opnieuw geopend")
                if not args.geen_venster:
                    open_window(url)
                return
            if time.monotonic() > until:
                tell("Laser Control is still running in the background. Wait a minute, or restart your computer.\n\n"
                     "De laserbediening draait nog op de achtergrond. Wacht een minuut, of start je computer opnieuw.")
                return
            try:
                write_json(WINDOW_FILE, {"poort": args.poort, "sleutel": ""})    # het vorige programma mag nu weg
            except OSError:
                pass
            time.sleep(0.4)
    try:
        write_json(WINDOW_FILE, {"poort": args.poort, "sleutel": token})
    except OSError:
        control.token = None
    write_log(f"-- programma gestart ({process_age():.1f} s na het klikken)")

    def free_port():
        if control.phone.server:
            control.phone.server.shutdown()
            control.phone.server.server_close()
        server.shutdown()
        server.server_close()
    control.free_port = free_port
    threading.Thread(target=server.serve_forever, daemon=True).start()
    control.laser.start()
    control.laser.show("verbinding", [])
    if control.phone.wanted:
        try:
            control.phone.start()
        except ValueError as error:
            write_log(f"-- {error}")
    url = f"http://127.0.0.1:{args.poort}/?s={token}"
    if sys.stdout:
        print(f"Laserbediening: {url}\nSluit het venster in de browser om te stoppen (of druk hier op Ctrl+C).", flush=True)
    if not args.geen_venster:
        open_window(url)
    try:
        control.watch()
    except KeyboardInterrupt:
        control.laser.close()
        control.done.wait(25)
        free_port()
    write_log("-- programma gestopt")


# ---------------------------------------------------------------- scrolltekst
# Hieronder staat scroll_text.py uit github.com/aderusha/lightelf_laser.
#
# MIT License
#
# Copyright (c) 2026 LightElf Laser contributors
#
# Permission is hereby granted, free of charge, to any person obtaining a copy
# of this software and associated documentation files (the "Software"), to deal
# in the Software without restriction, including without limitation the rights
# to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is
# furnished to do so, subject to the following conditions:
#
# The above copyright notice and this permission notice shall be included in all
# copies or substantial portions of the Software.
#
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
# AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
# OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
# SOFTWARE.

def _x(value: float, width: int = 4) -> str:
    r = int(round(value))
    if r < 0:
        r = 0x8000 | (-r)
    return ("0000" + format(r, "x"))[-width:]


def _m(high: int, low: int) -> int:
    return ((high << 4) | (low & 0x0F)) & 0xFF


def _layout(xys, scale):
    """Calculate per-char widths, trailing pad chars, and viewport segments."""
    last = -1
    widths = []
    total = 0
    for stroke in xys:
        if last != stroke[0]:
            last = stroke[0]
            widths.append(stroke[2] * scale)
            total += stroke[2]
    pad = []
    acc = 0
    for _ in range(9):
        last += 1
        pad.append([last, [{"x": total / 2 + 100 + acc, "y": 0, "z": 0}], 200, 200])
        acc += 200
        widths.append(200 * scale)

    def wrap(ws, limit):
        run = 0
        out = []
        n = 0
        a = 0
        for i in range(len(ws)):
            if run + ws[i] <= limit:
                a += 1
                out.append([n, a])
                run += ws[i]
            else:
                c = run
                while True:
                    if c <= limit:
                        a += 1
                        out.append([n, a])
                        run = c + ws[i]
                        break
                    if c > limit and c - ws[n] < limit:
                        a += 1
                        out.append([n, a])
                        run += ws[i]
                        break
                    c -= ws[n]
                    run -= ws[n]
                    n += 1
                    a -= 1
        return out

    windows = wrap(widths, 800)
    se1 = "".join(_x(w[0], 2) for w in windows)
    se2 = "".join(_x(w[1], 2) for w in windows)
    return xys + pad, se1, se2, (-acc * scale) / 2


def _build_group(xys, time_val, feats, ver=0, solid_color=None):
    """Port of V(): geometry + per-char metadata for one text group.

    solid_color None -> cycle colors 1..7 per stroke (rainbow); otherwise draw
    every lit point in that single color index.
    """
    if not xys:
        return None
    points_total = 0
    char_count = 0
    last_char = -1
    geom = ""
    ver_hex = _x(ver, 2)
    char_points = ""
    char_widths = ""
    color = 6  # cycles 1..7 per stroke -> rainbow
    pts_in_char = 0
    time_hex = _x(int(10 * time_val) if feats.get("textDecimalTime") else int(time_val), 2)

    expanded, se1, se2, offset = _layout(xys, 0.5)
    for stroke in expanded:
        if last_char != stroke[0]:
            last_char = stroke[0]
            if char_count > 0:
                char_points += _x(pts_in_char, 2)
                pts_in_char = 0
            char_count += 1
            char_widths += _x(round(0.5 * stroke[2]), 2)
            if len(stroke[1]) > 1:
                color += 1
        if color >= 8:
            color = 1
        pts = stroke[1]
        pts_in_char += len(pts)
        for ti in range(len(pts)):
            points_total += 1
            pt = pts[ti]
            x_ = round(0.5 * pt["x"] + offset)
            y_ = round(0.5 * pt["y"])
            blank = int(pt["z"])
            col = color if solid_color is None else solid_color
            if ti == 0:
                col = 0
                blank = 1
            if ti == len(pts) - 1:
                blank = 1
            if len(pts) == 1:
                blank = int(pt["z"])
            if feats.get("textStopTime") and len(pts) > 1:
                if col == 0:
                    blank = 2
                elif (ti < len(pts) - 1 and int(pts[ti + 1].get("s", 1)) == 0) or ti == len(pts) - 1:
                    blank = 3
            if feats.get("cmdNewType"):
                geom += _x(x_) + _x(y_) + _x(col, 2) + _x(_m(0, blank), 2)
            else:
                geom += _x(x_) + _x(y_) + _x(_m(col, blank), 2)
    char_points += _x(pts_in_char, 2)
    if points_total == 0:
        return None
    return {
        "cnt": points_total,
        "charCount": char_count,
        "cmd": geom,
        "charWidthCmd": char_widths,
        "charPointCmd": char_points,
        "se1": se1,
        "se2": se2,
        "ver": ver_hex,
        "time": time_hex,
    }


def build_a0(groups, feats, ver=0, solid_color=None):
    """Port of getXysCmdArr(): assemble the full A0...A4 text command."""
    built = [
        g
        for g in (
            _build_group(grp["xys"], grp.get("time", 5), feats, ver, solid_color)
            for grp in groups
        )
        if g
    ]
    if not built:
        return ""
    total_pts = sum(g["cnt"] for g in built)
    total_chars = sum(g["charCount"] for g in built)
    s = "".join(g["cmd"] for g in built)
    k = _x(len(built), 2)
    character_counts = "".join(_x(g["charCount"], 2) for g in built)
    p = "".join(g["charWidthCmd"] for g in built)
    d = "".join(g["charPointCmd"] for g in built)
    g1 = "".join(g["se1"] for g in built)
    g2 = "".join(g["se2"] for g in built)
    m = "".join(g["ver"] for g in built)
    j = "".join(g["time"] for g in built)
    return (
        "A0A1A2A3" + _x(total_pts) + _x(total_chars, 2) + s + k + character_counts + p + d + g1 + g2 + m + j + "A4A5A6A7"
    ).upper()


def text_to_xys(text, font_name, unit):
    """Hershey strokes -> scroll xys: list of [charIdx, [{x,y,z,s}], width, width].

    Each Hershey stroke becomes one xys entry; multi-stroke glyphs share charIdx.
    Coordinates are in ~2x device space (the layout scales by 0.5). Y flipped (up+).
    """
    font = load_font(font_name)
    xys = []
    pen_x = 0.0
    space = 16.0
    for char_idx, ch in enumerate(text):
        glyph = font.glyph_for_char(ch)
        if ch == " " or glyph is None:
            pen_x += space
            continue
        x_off = pen_x - glyph.left
        for stroke in glyph.strokes:
            pts = [{"x": (px + x_off) * unit, "y": -py * unit, "z": 0, "s": 1} for (px, py) in simplify(stroke, 0.7)]
            if len(pts) >= 2:
                xys.append([char_idx, pts, glyph.width * unit, glyph.width * unit])
        pen_x += glyph.width if glyph.width > 0 else space
    # Center the text around x=0; the layout places the trailing gap/pad chars
    # at total/2 + 100 assuming this. Without
    # this, long text runs off-screen and only the first chars ever scroll in.
    half = (pen_x * unit) / 2.0
    for entry in xys:
        for pt in entry[1]:
            pt["x"] -= half
    return xys


def build_scroll_a0(
    text,
    font_name,
    unit,
    time_val=5,
    solid_color=None,
    *,
    text_stop_time=True,
    cmd_new_type=False,
    text_decimal_time=False,
):
    """Top-level: build the A0 text command for `text`.

    solid_color None -> rainbow (cycle per stroke); otherwise a single color index.
    """
    feats = {
        "textStopTime": text_stop_time,
        "cmdNewType": cmd_new_type,
        "textDecimalTime": text_decimal_time,
    }
    xys = text_to_xys(text, font_name, unit)
    return build_a0([{"xys": xys, "time": time_val}], feats, ver=0, solid_color=solid_color)


# ---------------------------------------------------------------- venster (HTML)

PHONE_PAGE = r'''<!DOCTYPE html><html lang="nl"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover"><meta name="theme-color" content="#0e1116"><title>Laser Control</title><style>
*{box-sizing:border-box;-webkit-tap-highlight-color:transparent}body{margin:0;background:#0e1116;color:#e9eef5;font:17px/1.4 system-ui,sans-serif;padding:14px 14px calc(104px + env(safe-area-inset-bottom))}
h2{font-size:15px;margin:0 0 10px;color:#9fb0c5;font-weight:600}.k{background:#181d25;border:1px solid #2b3442;border-radius:16px;padding:16px;margin-bottom:14px}
button{font:inherit;color:inherit;background:#232b37;border:1px solid #36425a;border-radius:14px;padding:15px 12px;width:100%;touch-action:manipulation}button:active{transform:scale(.98);background:#2d3747}button:disabled{opacity:.4}
.g{background:#35d07f;border-color:#35d07f;color:#04250f;font-weight:700}.r{display:grid;grid-template-columns:1fr 1fr;gap:10px}#uit{position:fixed;left:14px;right:14px;bottom:calc(14px + env(safe-area-inset-bottom));width:auto;background:#ef3b4d;border-color:#ef3b4d;color:#fff;font-weight:800;font-size:20px;padding:20px;box-shadow:0 0 30px 20px #0e1116}
#nu{font-size:22px;font-weight:700;overflow-wrap:anywhere}#straks,#stand{color:#9fb0c5}#stand{display:flex;gap:8px;align-items:center;margin-bottom:8px;font-size:15px}#stand i{width:11px;height:11px;border-radius:50%;background:#59657a;flex:none}#stand i.a{background:#35d07f}#stand i.f{background:#ef3b4d}
input[type=text]{width:100%;font:inherit;background:#0c0f13;color:inherit;border:1px solid #36425a;border-radius:12px;padding:14px;margin-bottom:10px}input[type=range]{width:100%;height:34px;accent-color:#35d07f}
.b{display:flex;gap:8px;align-items:center;padding:10px 0;border-top:1px solid #2b3442}.b:first-child{border:0}.b div{flex:1;min-width:0;overflow-wrap:anywhere}.b small{display:block;color:#9fb0c5}.b button{width:auto;min-width:54px;padding:12px}.l{text-align:left;margin-bottom:8px}.l.nu{border-color:#35d07f;color:#35d07f}.l small{color:#9fb0c5;float:right}
.kl{display:flex;gap:10px;margin-bottom:12px}.kl button{width:40px;height:40px;border-radius:50%;padding:0;border:3px solid transparent}.kl button.a{border-color:#fff}#m{min-height:22px;color:#ffd166;margin-top:8px}label{display:flex;gap:10px;align-items:center}input[type=checkbox]{width:22px;height:22px;accent-color:#35d07f}[hidden]{display:none!important}
</style></head><body>
<div class="k"><div id="stand"><i id="lamp"></i><span id="tekst"></span></div><div id="nu"></div><div id="straks"></div><div class="r" style="margin-top:14px"><button class="g" id="start"></button><button id="volgende"></button><button id="donker"></button><button id="figuren"></button></div><div id="m" role="alert"></div></div>
<div class="k"><h2 id="tv"></h2><input type="range" id="volume" min="0" max="100"></div>
<div class="k"><h2 id="tt"></h2><input type="text" id="bericht" maxlength="80"><div class="kl" id="kleuren"></div><button id="stuur"></button></div>
<div class="k"><h2 id="tg"></h2><label><input type="checkbox" id="open"><span id="to"></span></label><div id="gasten" style="margin-top:8px"></div></div>
<div class="k"><h2 id="tl"></h2><div id="lijst"></div></div>
<button id="uit"></button>
<script>
const T={nl:{start:"Start de avond",pauze:"Pauze",volgende:"Volgende",donker:"Even donker",figuren:"Feestfiguren",uit:"LASER UIT",volume:"Volume van de muziek",tekst:"Tekst op de laser",stuur:"Stuur",gasten:"Berichten van gasten",open:"Gasten mogen berichten sturen",geen:"Nog geen berichten.",lijst:"Afspeellijst",leeg:"De afspeellijst is leeg. Maak hem op de computer.",weg:"Geen contact met de computer.",venster:"Het programma op de computer staat niet open.",niets:"Er speelt niets",straks:"Straks: ",goed:"Goedgekeurd, komt tussen de shows.",verstuurd:"Verstuurd.",uitok:"Uit-opdracht verstuurd. Kijk of de laser echt uit is.",ph:"Typ een korte tekst"},
en:{start:"Start the evening",pauze:"Pause",volgende:"Next",donker:"Blackout",figuren:"Party figures",uit:"LASER OFF",volume:"Music volume",tekst:"Text on the laser",stuur:"Send",gasten:"Guest messages",open:"Guests may send messages",geen:"No messages yet.",lijst:"Playlist",leeg:"The playlist is empty. Create it on the computer.",weg:"No contact with the computer.",venster:"The program on the computer is not open.",niets:"Nothing is playing",straks:"Next: ",goed:"Approved, shown between shows.",verstuurd:"Sent.",uitok:"Off command sent. Check that the laser is really off.",ph:"Type a short text"}}["@@TAAL@@"];
const $=i=>document.getElementById(i),K={geel:"#ffd400",groen:"#22e05a",cyaan:"#19e3ff",paars:"#e052ff",rood:"#ff4040",wit:"#fff"};let kleur="geel",mk,sleept=0;
for(const[i,t]of[["volgende","volgende"],["donker","donker"],["figuren","figuren"],["uit","uit"],["tv","volume"],["tt","tekst"],["stuur","stuur"],["tg","gasten"],["to","open"],["tl","lijst"]])$(i).textContent=T[t];$("bericht").placeholder=T.ph;
function zeg(t){$("m").textContent=t;clearTimeout(mk);mk=setTimeout(()=>$("m").textContent="",5000)}
async function doe(d,ok){try{const r=await fetch(location.pathname.replace(/\/$/,"")+"/doe",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(d)}),a=await r.json();if(a.fout){zeg(a.fout=="venster"?T.venster:a.fout);return false}if(ok)zeg(ok);kijk();return true}catch{zeg(T.weg);return false}}
$("uit").onclick=()=>doe({wat:"uit"},T.uitok);$("volgende").onclick=()=>doe({wat:"volgende"});$("donker").onclick=()=>doe({wat:"donker"});$("figuren").onclick=()=>doe({wat:"figuren"});$("start").onclick=()=>doe({wat:$("start").dataset.w});
$("volume").oninput=()=>sleept=Date.now();$("volume").onchange=e=>{sleept=Date.now();doe({wat:"volume",v:+e.target.value})};$("open").onchange=e=>doe({wat:"open",aan:e.target.checked});
$("kleuren").append(...Object.entries(K).map(([n,c])=>{const b=document.createElement("button");b.style.background=c;b.setAttribute("aria-label",n);b.className=n==kleur?"a":"";b.onclick=()=>{kleur=n;[...$("kleuren").children].forEach(x=>x.className=x==b?"a":"")};return b}));
$("stuur").onclick=async()=>{const t=$("bericht").value.trim();if(t&&await doe({wat:"bericht",tekst:t,kleur},T.verstuurd))$("bericht").value=""};$("bericht").onkeydown=e=>{if(e.key=="Enter")$("stuur").click()};
const tijd=s=>s==null?"":Math.floor(s/60)+":"+String(Math.floor(s%60)).padStart(2,"0");let oudB="",oudL="";
async function kijk(){try{const n=await(await fetch(location.pathname.replace(/\/$/,"")+"/stand")).json(),a=n.avond||{};$("tekst").textContent=n.venster?n.tekst||"":T.venster;$("lamp").className=n.soort=="fout"?"f":n.aan?"a":"";$("nu").textContent=a.tekst||T.niets;$("straks").textContent=a.straks?T.straks+a.straks:"";$("start").textContent=a.loopt?T.pauze:T.start;$("start").dataset.w=a.loopt?"pauze":"start";$("start").className=a.loopt?"":"g";$("start").disabled=!(a.lijst||[]).length;$("volgende").disabled=!a.loopt;if(Date.now()-sleept>2500&&a.volume!=null)$("volume").value=a.volume;$("open").checked=n.open;
  let k=JSON.stringify(n.berichten);if(k!=oudB){oudB=k;$("gasten").replaceChildren(...n.berichten.map(m=>{const d=document.createElement("div"),t=document.createElement("div"),s=document.createElement("small");d.className="b";t.textContent=m.tekst;s.textContent=(m.naam?m.naam+" ":"")+(m.status=="nieuw"?"":T.goed);t.append(s);d.append(t);const kn=(x,c,f,l)=>{const b=document.createElement("button");b.textContent=x;b.className=c;b.setAttribute("aria-label",l);b.onclick=f;d.append(b)};if(m.status=="nieuw")kn("✓","g",()=>doe({wat:"bericht",id:m.id,actie:"goed"}),"OK");kn("✕","",()=>doe({wat:"bericht",id:m.id,actie:"weg"}),"X");return d}));if(!n.berichten.length)$("gasten").textContent=T.geen}
  k=JSON.stringify([a.lijst,a.nu]);if(k!=oudL){oudL=k;$("lijst").replaceChildren(...(a.lijst||[]).map((r,i)=>{const b=document.createElement("button"),s=document.createElement("small");b.className="l"+(i==a.nu?" nu":"");b.textContent=r.naam;s.textContent=r.vast||tijd(r.duur);b.append(s);b.disabled=!!r.vast;b.onclick=()=>doe({wat:"speel",i});return b}));if(!(a.lijst||[]).length)$("lijst").textContent=T.leeg}}catch{$("tekst").textContent=T.weg;$("lamp").className="f"}}
(async function lus(){await kijk();setTimeout(lus,document.hidden?5000:1200)})();
</script></body></html>
'''
GUEST_PAGE = r'''<!DOCTYPE html><html lang="nl"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><meta name="theme-color" content="#0e1116"><title>Laser</title><style>
*{box-sizing:border-box}body{margin:0;min-height:100vh;background:radial-gradient(circle at 50% -10%,#1c3a4a,#0e1116 60%);color:#e9eef5;font:18px/1.45 system-ui,sans-serif;display:flex;flex-direction:column;justify-content:center;padding:24px;max-width:520px;margin:auto}
h1{font-size:28px;line-height:1.2;margin:0 0 8px}p{color:#a9b9cc;margin:0 0 20px}input{width:100%;font:inherit;background:#0c0f13;color:inherit;border:1px solid #3b4961;border-radius:14px;padding:16px;margin-bottom:12px}button{width:100%;font:inherit;font-weight:700;background:#35d07f;color:#04250f;border:0;border-radius:14px;padding:18px}button:disabled{opacity:.4}#m{min-height:28px;margin-top:16px;font-weight:600}#t{float:right;color:#a9b9cc;font-size:14px;margin:-6px 4px 10px}
</style></head><body><h1 id="h"></h1><p id="u"></p><form id="f"><input id="b" maxlength="40" autocomplete="off" required><span id="t">0/40</span><input id="n" maxlength="15" autocomplete="off"><button id="k"></button></form><div id="m" role="status"></div><script>
const T={nl:{h:"Jouw tekst op de laser",u:"Typ een korte tekst. Na goedkeuring verschijnt hij tussen de shows op de muur. Emoji kan de laser niet tekenen.",b:"Bijvoorbeeld: Proost allemaal!",n:"Je naam (mag leeg)",k:"Verstuur",goed:"Verstuurd! Houd de muur in de gaten.",dicht:"Er kunnen nu geen berichten worden gestuurd.",wacht:"Even wachten, je kunt elke 10 seconden iets sturen.",vol:"Het is druk. Probeer het over een paar minuten nog eens.",leeg:"Typ eerst een tekst met letters of cijfers.",weg:"Geen verbinding. Zit je op de wifi van dit huis?"},
en:{h:"Your text on the laser",u:"Type a short text. Once approved, it appears on the wall between the shows. The laser cannot draw emoji.",b:"For example: Cheers everyone!",n:"Your name (optional)",k:"Send",goed:"Sent! Keep an eye on the wall.",dicht:"Messages are closed right now.",wacht:"Please wait, you can send something every 10 seconds.",vol:"It is busy. Please try again in a few minutes.",leeg:"Type some letters or numbers first.",weg:"No connection. Are you on this house's wifi?"}}["@@TAAL@@"],$=i=>document.getElementById(i);
$("h").textContent=T.h;$("u").textContent=T.u;$("b").placeholder=T.b;$("n").placeholder=T.n;$("k").textContent=T.k;try{$("n").value=localStorage.naam||""}catch{}$("b").oninput=()=>$("t").textContent=$("b").value.length+"/40";
$("f").onsubmit=async e=>{e.preventDefault();$("k").disabled=true;try{localStorage.naam=$("n").value}catch{}try{const a=await(await fetch(location.pathname.replace(/\/$/,"")+"/stuur",{method:"POST",body:JSON.stringify({tekst:$("b").value,naam:$("n").value})})).json();$("m").textContent=T[a.fout]||(a.fout?a.fout:T.goed);if(!a.fout){$("b").value="";$("t").textContent="0/40"}}catch{$("m").textContent=T.weg}setTimeout(()=>$("k").disabled=false,1500)};
</script></body></html>
'''
PAGE = r'''<!doctype html>
<html lang="nl"><head><meta charset="utf-8"><title>Laserbediening</title>
<link rel="icon" href="data:,"><meta name="viewport" content="width=device-width,initial-scale=1">
<style>
:root{--bg:#101318;--vlak:#181d25;--vlak2:#212834;--rand:#313b4a;--tekst:#e9edf3;--zacht:#9aa7b8;--groen:#37d67a;--geel:#ffcc4d;--rood:#e5364b;--blauw:#5aa2ff}
*{box-sizing:border-box}html,body{height:100%;margin:0}
body{background:var(--bg);color:var(--tekst);font:15px/1.45 "Segoe UI",system-ui,sans-serif;display:grid;grid-template:64px 1fr/168px 1fr;overflow:hidden}
button,select,input,textarea{font:inherit;color:inherit}
button{background:var(--vlak2);border:1px solid var(--rand);border-radius:8px;padding:8px 14px;cursor:pointer;white-space:nowrap}
button:hover{border-color:#5b6b82}button:disabled{opacity:.4;cursor:default}
button.hoofd{background:var(--groen);border-color:var(--groen);color:#062612;font-weight:600}
button.aan{border-color:var(--groen);color:var(--groen)}
:focus-visible{outline:2px solid var(--blauw);outline-offset:2px}
select,input[type=datetime-local],input[type=text],input[type=number],textarea{background:#0c0f13;border:1px solid var(--rand);border-radius:8px;padding:7px 10px}
input[type=range]{accent-color:var(--groen);width:100%}input[type=checkbox]{accent-color:var(--groen);width:17px;height:17px;vertical-align:-3px}
label{color:var(--zacht)}label.vink{color:var(--tekst);cursor:pointer}
header{grid-column:1/3;display:flex;align-items:center;gap:14px;padding:0 16px;background:var(--vlak);border-bottom:1px solid var(--rand)}
header h1{font-size:17px;margin:0;width:138px}
#stand{flex:1;display:flex;align-items:center;gap:10px;min-width:0}#stand span{overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
#lampje{width:12px;height:12px;border-radius:50%;background:#59657a;flex:none}#lampje.aan{background:var(--groen);box-shadow:0 0 10px var(--groen)}#lampje.fout{background:var(--rood)}#lampje.bezig{background:var(--geel)}
#uit{background:var(--rood);border-color:var(--rood);color:#fff;font-weight:700;font-size:17px;padding:10px 26px}
nav{background:var(--vlak);border-right:1px solid var(--rand);padding:12px 10px;display:flex;flex-direction:column;gap:6px}
nav button{text-align:left;background:none;border-color:transparent;font-size:16px;padding:11px 14px}
#laserlamp{width:12px;height:12px;border-radius:50%;background:#59657a;flex:none}#laserlamp.aan{background:var(--groen)}nav button.aan{background:var(--vlak2);color:var(--tekst);border-color:var(--rand);font-weight:600}
main{overflow:auto;padding:16px;min-width:0}
section{display:none;height:100%}section.aan{display:flex;flex-direction:column;gap:14px}
[hidden]{display:none!important}#talen{display:flex;gap:6px;margin-right:8px}#talen button{padding:6px;line-height:0;opacity:.45;border:2px solid transparent}#talen button.aan{opacity:1;border-color:#35d07f}.bewerkbalk{border-color:#35d07f;margin-bottom:12px}.rij{display:flex;gap:10px;align-items:center;flex-wrap:wrap}.vul{flex:1}
.kaart{background:var(--vlak);border:1px solid var(--rand);border-radius:12px;padding:14px}
.kaart h2{font-size:15px;margin:0 0 10px}.uitleg{color:var(--zacht);font-size:14px;margin:0}
.paginas{display:flex;gap:6px;flex-wrap:wrap}.paginas button{padding:5px 12px;border-radius:99px;font-size:14px}
.twee{display:grid;grid-template-columns:minmax(0,1fr) 290px;gap:14px;flex:1;min-height:0}
.zij{display:flex;flex-direction:column;gap:14px;overflow:auto}
.raster{display:grid;grid-template-columns:repeat(10,minmax(64px,1fr));gap:7px;align-content:start;overflow:auto}
.vak{position:relative;background:#000;border:1px solid var(--rand);border-radius:9px;padding:4px;cursor:pointer;display:flex;flex-direction:column;align-items:center;color:var(--tekst);min-width:0;white-space:normal}
.vak canvas{width:100%;aspect-ratio:1;display:block}
.vak span{font-size:12px;line-height:1.2;height:2.4em;overflow:hidden;text-align:center;color:#c6cfdb;width:100%;overflow-wrap:anywhere}
.vak kbd{position:absolute;top:4px;left:7px;color:var(--geel);font:600 13px "Segoe UI",sans-serif}
.vak{border-bottom:3px solid var(--soort,var(--rand))}.vak.aan{border-color:var(--groen);box-shadow:0 0 0 2px var(--groen)}
.kleuren{display:flex;gap:6px;flex-wrap:wrap}.kleuren button{width:30px;height:30px;padding:0;border-radius:50%;border:2px solid var(--rand)}.kleuren button.aan{border-color:#fff;box-shadow:0 0 0 2px var(--groen)}
.kleuren button.woord{width:auto;border-radius:99px;padding:0 11px;font-size:13px}
.veld{margin-bottom:12px}.veld>label{display:flex;justify-content:space-between;margin-bottom:4px;font-size:14px}
.knoppen{display:flex;gap:6px;flex-wrap:wrap}.knoppen button{padding:5px 11px;font-size:14px}
#pad{width:100%;height:120px;background:#000;border-radius:8px;cursor:crosshair;touch-action:none}
#maatlamp{width:16px;height:16px;border-radius:50%;background:#444;display:inline-block}
#bericht{width:100%;min-height:130px;font-size:19px;resize:vertical}
#beelden{display:flex;gap:10px;flex-wrap:wrap}.beeld{background:#000;border:1px solid var(--rand);border-radius:9px;padding:6px;text-align:center;font-size:13px;color:var(--zacht)}.beeld{cursor:pointer}.beeld.aan{border-color:var(--groen);box-shadow:0 0 0 2px var(--groen)}.beeld canvas{width:150px;height:110px;display:block}
.tekenen{display:grid;grid-template-columns:auto minmax(0,1fr) 330px;gap:14px;flex:1;min-height:0}
#tekenvlak{background:#000;border-radius:12px;border:1px solid var(--rand);width:100%;height:100%;touch-action:none;cursor:default}
.gereedschap{display:flex;flex-direction:column;gap:6px}.palet{display:grid;grid-template-columns:repeat(5,1fr);gap:6px}.palet .vak span{display:none}
#rijtje{display:flex;gap:6px;min-height:58px;align-items:center;overflow-x:auto;background:#0c0f13;border-radius:9px;padding:5px 8px}#rijtje canvas{width:48px;height:48px;background:#000;border-radius:6px;cursor:pointer;flex:none}
#lijnvak{position:relative;overflow-x:scroll;overflow-y:hidden;background:#0b0e12;border:1px solid var(--rand);border-radius:12px;height:276px;flex:none}
#lijn{position:sticky;left:0;display:block}#lengte{position:absolute;top:0;left:0;height:1px}
#tijd{font:600 24px Consolas,monospace;min-width:118px}
.onder{display:grid;grid-template-columns:310px minmax(0,1fr) 270px;gap:14px;flex:1;min-height:260px}.onder>.kaart{overflow:auto}
#voorbeeld{width:100%;height:150px;background:#000;border-radius:9px}
#bieb .raster{grid-template-columns:repeat(auto-fill,minmax(74px,1fr));overflow:visible}
.geest{position:fixed;width:60px;height:60px;background:#000;border:2px solid var(--blauw);border-radius:8px;z-index:9;pointer-events:none;opacity:.9}#menu button:disabled{opacity:.4}#melding{position:fixed;bottom:20px;left:50%;transform:translateX(-50%);background:#2b3443;border:1px solid var(--rand);border-left:5px solid var(--groen);padding:12px 20px;border-radius:10px;max-width:640px;display:none;z-index:9;white-space:pre-line}#melding.fout{border-left-color:var(--rood)}
dialog{background:var(--vlak);color:var(--tekst);border:1px solid var(--rand);border-radius:14px;max-width:900px;padding:20px}dialog::backdrop{background:#000a}
#galerij{display:grid;grid-template-columns:repeat(10,1fr);gap:6px;max-height:46vh;overflow:auto}#galerij img{width:100%;border-radius:6px;cursor:pointer;border:2px solid transparent}#galerij img.aan{border-color:var(--groen)}
#menu{position:fixed;background:var(--vlak2);border:1px solid var(--rand);border-radius:10px;padding:5px;display:none;z-index:8;flex-direction:column}#menu button{border:0;text-align:left}
.kaal{background:none;border:0;padding:2px;line-height:0;flex:none}.bereik rect,.bereik circle{fill:#3b4656}.bereik .vol{fill:var(--tekst)}.bereik.zwak .vol{fill:var(--rood)}#biebpaginas{position:sticky;top:-14px;z-index:2;background:var(--vlak);margin:0 -14px 4px;padding:8px 14px 10px;border-bottom:1px solid var(--rand)}
.avrij{display:flex;gap:8px;align-items:center;padding:9px 0;border-bottom:1px solid var(--rand);flex-wrap:wrap}.avrij b{flex:1;min-width:150px;overflow-wrap:anywhere}.avrij.nu b{color:var(--groen)}.avrij button{padding:7px 11px}.qr{width:100%;max-width:240px;display:block;margin:0 auto;border-radius:8px;image-rendering:pixelated}input[type=time]{background:#0c0f13;border:1px solid var(--rand);border-radius:8px;padding:6px 8px;color:inherit;color-scheme:dark}
.lm{display:grid;grid-template-columns:minmax(0,1fr) 330px;gap:14px;flex:1;min-height:0}#lmbeeld{width:100%;height:100%;min-height:240px;background:#000;border:1px solid var(--rand);border-radius:12px;display:block}.meter{height:12px;background:#0c0f13;border-radius:6px;overflow:hidden;margin:4px 0 6px}.meter i{display:block;height:100%;transform-origin:left;transform:scaleX(0)}#lmraster{grid-template-columns:repeat(auto-fill,minmax(66px,1fr))}#lmtel{width:16px;height:16px;border-radius:50%;background:#444;display:inline-block}
.waarschuwing{border-color:#8a6a1c;background:#2a2412}
@media(max-width:1250px){.onder{grid-template-columns:280px minmax(0,1fr)}.tekenen{grid-template-columns:auto minmax(0,1fr) 270px}.twee{grid-template-columns:minmax(0,1fr) 260px}}
</style></head><body>
<header><h1>Laserbediening</h1><div id="stand"><button id="bereik" class="kaal"></button><i id="lampje"></i><span id="standtekst" role="status">Starten...</span><button id="laserknop">Zoek laser</button></div>
<span id="talen"><button data-t="en" title="English"><svg viewBox="0 0 60 30" width="30" height="20" preserveAspectRatio="none" aria-hidden="true"><path fill="#012169" d="M0 0h60v30H0z"/><path stroke="#fff" stroke-width="6" d="M0 0l60 30M60 0L0 30"/><path stroke="#C8102E" stroke-width="2.4" d="M0 0l60 30M60 0L0 30"/><path stroke="#fff" stroke-width="10" d="M30 0v30M0 15h60"/><path stroke="#C8102E" stroke-width="6" d="M30 0v30M0 15h60"/></svg></button><button data-t="nl" title="Nederlands"><svg viewBox="0 0 3 2" width="30" height="20" aria-hidden="true"><path fill="#AE1C28" d="M0 0h3v.67H0z"/><path fill="#fff" d="M0 .667h3v.667H0z"/><path fill="#21468B" d="M0 1.333h3V2H0z"/></svg></button></span><button id="donker" title="Beeld weg, laser blijft klaar staan (Backspace)">Even donker</button><button id="schermvullend" title="F11">Schermvullend</button><button id="uit">LASER UIT (Esc)</button></header>
<nav id="nav"><button data-s="live">Live</button><button data-s="tekst">Tekst</button><button data-s="tekenen">Tekenen</button><button data-s="show">Show maken</button><button data-s="avond" id="navavond">Avond</button><button data-s="livemuziek">Live muziek</button><button data-s="instellen">Instellen</button></nav>
<main>
<section id="live"><div class="paginas" id="paginas"></div><div class="rij"><p class="uitleg vul" id="paginauitleg"></p><button id="webcam">Foto's maken met webcam...</button></div><label class="vink" id="viavak" hidden><input type="checkbox" id="via"> Laat de computer deze reeksen spelen (trager, maar werkt ook als de laser een reeks niet snapt)</label>
<div class="twee"><div class="raster" id="raster"></div><div class="zij">
<div class="kaart"><h2>Aanpassen</h2><div class="veld"><label>Kleur</label><div class="kleuren" id="livekleur"></div></div>
<div class="veld"><label>Grootte <b id="groottetekst">100%</b></label><input type="range" id="grootte" min="20" max="100" value="100"></div>
<div class="veld"><label>Beweging</label><div class="knoppen" id="livebeweging"></div></div>
<div class="veld"><label>Projectieformaat <b class="formaattekst"></b></label><input type="range" class="formaat" min="10" max="100"></div>
<div class="veld"><label>Plaats (tekst en tekeningen)</label><canvas id="pad"></canvas></div>
<div class="veld"><label>Snelheid <b id="sneltekst">70</b></label><input type="range" id="snelheid" min="5" max="100" value="70"></div>
<p><label class="vink"><input type="checkbox" id="mic"> Laseranimaties reageren op geluid</label></p><button id="herstel">Alles terugzetten</button></div>
<div class="kaart"><h2>Op de maat</h2><div class="rij"><input type="number" id="bpm" min="40" max="220" step="0.1" value="120" style="width:92px" aria-label="BPM"> BPM <i id="maatlamp"></i></div>
<p><button id="tik" style="width:100%">Tik mee (toets -)</button></p>
<div class="rij"><label for="tellen">Wissel elke</label><select id="tellen"><option>2<option>4<option selected>8<option>16<option>32</select><label>tellen</label></div>
<p><label class="vink"><input type="checkbox" id="willekeurig" checked> Willekeurige volgorde</label></p><button class="hoofd" id="auto" style="width:100%">Speel deze pagina</button></div></div></div></section>

<section id="tekst"><div class="kaart rij bewerkbalk" hidden><b></b><span class="vul"></span><button class="hoofd">Opslaan op dezelfde plek</button><button>Annuleren</button></div><div class="kaart"><textarea id="bericht" aria-label="Tekst voor de laser" placeholder="Typ je tekst. Een nieuwe regel wordt een nieuw beeld.">PROOST!
Gelukkig nieuwjaar</textarea>
<div class="rij" style="margin-top:12px"><div class="kleuren" id="tekstkleur"></div><label for="tekstbeweging">Beweging</label><select id="tekstbeweging"></select>
<label>Hoogte</label><input type="range" id="hoogte" min="60" max="300" value="300" style="width:130px"><label>Leestempo</label><select id="tempo"><option value="1.4">rustig<option value="1" selected>normaal<option value="0.75">snel</select></div>
<div class="rij" style="margin-top:14px"><button class="hoofd" id="toontekst">Toon op de laser (Ctrl+Enter)</button><button id="scrolltekst">Laat scrollen</button><label class="vink"><input type="checkbox" id="herhaaltekst" checked> Blijf herhalen</label><span class="vul"></span><label>Scrollsnelheid</label><input type="range" id="scrollsnel" min="10" max="100" value="50" style="width:110px"><button id="tekstinshow">In show</button><button id="tekstinraster">In mijn raster</button></div></div>
<div class="kaart vul"><h2>Zo komt het op de muur</h2><p class="uitleg" style="margin-bottom:10px">De tijd per beeld volgt vanzelf uit de lengte van de tekst. Klik een beeld aan om het een eigen kleur, beweging of tijd te geven.</p><div id="beelden"></div><div id="kaart" class="rij" style="margin-top:14px" hidden><b id="kaartnaam"></b><div class="kleuren" id="kaartkleur"></div><label for="kaartbeweging">Beweging</label><select id="kaartbeweging"></select><label for="kaartsec">Seconden</label><input type="number" id="kaartsec" min="1" max="60" step="0.1" style="width:80px"><button id="kaarttoon">Toon dit beeld</button><button id="kaartterug">Weer automatisch</button></div></div></section>

<section id="tekenen"><div class="kaart rij bewerkbalk" hidden><b></b><span class="vul"></span><button class="hoofd">Opslaan op dezelfde plek</button><button>Annuleren</button></div><div class="tekenen"><div class="gereedschap" id="gereedschap"></div>
<div style="display:flex;flex-direction:column;gap:10px;min-width:0;min-height:0"><div style="flex:1;min-height:220px"><canvas id="tekenvlak"></canvas></div>
<div class="rij"><button class="hoofd vul" id="toontekening" style="font-size:17px;padding:12px">Toon op de laser (Enter)</button><button id="terug" title="Ctrl+Z of Backspace">&#8592; Vorige</button><button id="verder" title="Ctrl+Y">Volgende &#8594;</button><button id="wis">Alles wissen</button></div>
<div class="rij"><div class="kleuren" id="penkleur"></div><label for="tekenbeweging">Beweging</label><select id="tekenbeweging"></select><span class="vul"></span><button id="dubbel" title="Ctrl+D">Dupliceren</button><button id="voorwerpweg" title="Delete">Weg</button><button id="svg">SVG openen</button><button id="tekeninginshow">In show</button><button id="tekeninginraster">In mijn raster</button></div></div>
<div class="zij"><div class="kaart"><div class="rij" style="margin-bottom:10px"><button id="palicoon" class="aan">Icoontjes</button><button id="palvorm">Vormen</button><button id="pallucide" hidden>Lucide</button></div><input type="text" id="zoek" placeholder="Zoek, bijvoorbeeld bier of maan" style="width:100%;margin-bottom:10px" aria-label="Zoek plaatje"><p class="uitleg" id="paluitleg" style="margin-bottom:8px"></p><div class="palet" id="palet"></div></div>
<div class="kaart"><h2>Achter elkaar</h2><p><label class="vink"><input type="checkbox" id="inrij"> Klik zet plaatjes in de rij</label></p><div id="rijtje"></div>
<div class="rij" style="margin-top:10px"><button class="hoofd" id="speelrij">Speel rij</button><input type="number" id="rijsec" min="2" max="60" value="3" style="width:66px" aria-label="Seconden per plaatje"><label>sec.</label></div>
<div class="rij" style="margin-top:8px"><button id="rijtekening">+ Tekening</button><button id="rijleeg">Leeg</button><button id="rijinshow">In show</button></div></div></div></div></section>

<section id="show"><div class="rij"><select id="openshow" style="width:185px" aria-label="Show openen"></select><button id="opslaan" title="Ctrl+S">Opslaan</button><button id="bewaarals">Opslaan als...</button><button id="beheer">Mijn shows...</button><button id="vpknop">Voorbeeldvideo...</button><button id="muziek">Muziek kiezen...</button><button id="songknop">Songtekst...</button><span id="muzieknaam" class="uitleg">Nog geen muziek</span><button id="muziekweg" hidden>Muziek weg</button><span class="vul"></span><button id="tekortknop" style="border-color:#ff4b4b;color:#ff8f8f" hidden></button><button id="klaarboven">Show klaarzetten...</button><button id="automatisch" disabled>Automatische show</button></div>
<div class="rij"><button class="hoofd" id="speel">Speel vanaf streep (spatie)</button><button id="stop">Stop</button><button id="luister" disabled>Alleen luisteren</button><label for="volume">Volume</label><input type="range" id="volume" min="0" max="100" value="100" style="width:120px"><b id="volumetekst" style="min-width:44px"></b><button id="speakerknop"></button><label class="vink"><input type="checkbox" id="herhaalshow"> Herhalen</label><span id="tijd">0:00.0</span><span class="vul"></span>
<label>BPM</label><input type="number" id="songbpm" step="0.01" style="width:88px" disabled><label>eerste tel</label><input type="number" id="songtel" step="0.01" style="width:80px" disabled><label class="vink"><input type="checkbox" id="vast" checked> Klik vast op maat</label><button id="opmaat" disabled>Alles op maat</button>
<span style="display:flex;gap:6px;margin-left:auto"><button id="zoomuit" title="Uitzoomen">−</button><button id="zoompas">Hele show</button><button id="zoomin" title="Inzoomen">+</button></span></div>
<div id="lijnvak" tabindex="0" aria-label="Tijdlijn"><div id="lengte"></div><canvas id="lijn"></canvas></div>
<div class="onder"><div class="kaart"><h2 id="bloknaam">Geen blok gekozen</h2><canvas id="voorbeeld"></canvas>
<div class="rij" style="margin-top:10px"><label for="blokbegin">Begint op</label><input type="number" id="blokbegin" min="0" step="0.1" style="width:84px"><label for="bloksec">duurt</label><input type="number" id="bloksec" min="0.5" step="0.1" style="width:88px" ><label>sec.</label></div>
<div id="blokstijl" style="margin-top:12px" hidden><input type="text" id="bloktekst" maxlength="80" aria-label="Tekst van dit blok" style="width:100%;margin-bottom:8px"><div class="kleuren" id="blokkleur"></div><div class="rij" style="margin-top:8px"><label for="blokbeweging">Beweging</label><select id="blokbeweging"></select></div></div>
<div class="knoppen" id="blokknoppen" style="margin-top:10px"><button id="bloktoon">Toon op laser</button><button id="blokbewerk">Bewerken</button><button id="blokkopie">Dupliceren</button><button id="blokknip">In tweeen bij streep</button><button id="blokweg">Weg (Delete)</button><button id="bloknul">Begint om 0:00</button></div>
<p class="uitleg" style="margin-top:12px">Nieuwe beelden komen bij de streep. Sleep blokken naar elke gewenste tijd; lege stukken zijn donker. Rechtsklik voor knippen, kopieren en plakken. Sleep over een leeg stuk om meer blokken te kiezen. Muiswiel zoomt, Shift+muiswiel schuift.</p><p class="uitleg" style="margin-top:8px">Muziek: sleep een nummer om het te verschuiven, ook over een ander nummer heen. Trek aan de witte blokjes voor een fade en aan het dB-getal voor het volume. Met Shift schuiven latere nummers en beelden mee.</p></div>
<div class="kaart" id="bieb"><h2>Klik om bij de streep te zetten, of sleep naar de tijdlijn</h2><div class="paginas" id="biebpaginas"></div><div class="raster" id="biebraster"></div></div>
<div class="kaart"><h2>Oud en nieuw</h2><p class="uitleg">Laat je show vanzelf beginnen op een vaste tijd, of precies om 0:00 aftellen tot nul.</p><p><button class="hoofd" id="klaarzetten" style="width:100%">Show klaarzetten...</button></p><p><button id="oefen15" style="width:100%">Oefen de laatste 15 tellen</button></p><p class="uitleg" id="klaartekst"></p><p class="uitleg">Shows kunnen flitsen. Waarschuw gasten met epilepsie.</p></div></div></section>

<section id="avond"><div class="rij"><button class="hoofd" id="avstart" style="font-size:17px;padding:12px 24px">Start de avond</button><button id="avvolgende" disabled>Volgende</button><b id="avnu" style="font-size:18px"></b><span class="uitleg" id="avstraks"></span></div>
<div class="lm"><div class="zij"><div class="kaart"><div class="rij" style="margin-bottom:10px"><h2 style="margin:0">Afspeellijst</h2><span class="vul"></span><select id="avkies" aria-label="Show toevoegen"></select></div><div id="avlijst"></div><p class="uitleg" id="avplan" style="white-space:pre-line;margin-top:12px;color:var(--tekst)"></p></div>
<div class="kaart"><div class="rij"><label for="avtussen">Figuren tussen de shows</label><input type="number" id="avtussen" min="5" max="600" style="width:80px"><label>sec.</label><label class="vink"><input type="checkbox" id="avherhaal"> Herhalen</label><label class="vink"><input type="checkbox" id="avberichten"> Berichten tonen tussen de shows</label></div><p class="uitleg" style="margin-top:10px">De lijst speelt van boven naar beneden. Een show met een vaste tijd begint precies dan: wat erboven staat vult de tijd ervoor en stopt op tijd. Wat eronder staat komt erna. Laser uit of een andere knop zet de avond op pauze.</p></div><div class="kaart"><h2>Berichten</h2><div id="berichten"></div></div></div>
<div class="zij"><div class="kaart"><h2>Bedienen met je telefoon</h2><label class="vink"><input type="checkbox" id="telaan"> Telefoonkoppeling aan</label><p class="uitleg" id="telwacht" style="margin-top:8px">Windows vraagt een keer om toestemming. Kies dan Ja. Alleen apparaten op je eigen netwerk kunnen erbij.</p><div id="telstatus" style="margin-top:10px" hidden><b id="telstatust"></b><p class="uitleg" id="telstatusu" style="margin:4px 0 8px"></p><button id="telfix">Toegang instellen...</button></div><button id="telregel" style="margin-top:8px" hidden>Toegang weer weghalen...</button><div id="telvak" hidden><p class="uitleg" style="margin:10px 0">Scan met de camera van je telefoon. Je telefoon moet op dezelfde wifi zitten als deze computer.</p><canvas id="telqr" class="qr"></canvas><p class="uitleg" id="teladres" style="overflow-wrap:anywhere;font-size:12px"></p><select id="telkeus" aria-label="Netwerk" style="width:100%;margin:6px 0"></select>
<h2 style="margin-top:18px">Code voor je gasten</h2><label class="vink"><input type="checkbox" id="gastopen"> Gasten mogen berichten sturen</label><canvas id="gastqr" class="qr" style="margin-top:10px"></canvas><p class="uitleg" id="gastadres" style="overflow-wrap:anywhere;font-size:12px"></p><div class="rij"><button id="gastgroot">Groot tonen...</button><button id="telnieuw">Nieuwe codes</button></div></div><p class="uitleg" id="telgeen" hidden>Geen netwerk gevonden. Verbind deze computer met je wifi.</p></div></div></div></section>

<section id="livemuziek"><div class="rij"><button class="hoofd" id="lmstart" style="font-size:17px;padding:12px 24px">Start Live Mode</button><label for="lmbron">Geluid van</label><select id="lmbron"><option value="computer">Deze computer</option><option value="microfoon">Microfoon</option></select><label class="vink"><input type="checkbox" id="lmlaser" checked> Naar de laser</label><span class="uitleg" id="lmstatus">Uit</span><span class="vul"></span><i id="lmtel"></i><b id="lmbpm" style="min-width:110px"></b></div>
<p class="uitleg">Bij Deze computer vraagt de browser wat je wilt delen: kies je hele scherm en zet Ook systeemaudio delen aan. Alleen het geluid wordt gebruikt, en alles blijft op je computer. Lukt dat niet, dan luistert het programma met de microfoon.</p>
<div class="lm"><canvas id="lmbeeld"></canvas><div class="zij"><div class="kaart"><h2>Wat het geluid doet</h2>
<div class="veld"><label for="lmbas"><span>Bas: pulseren op de maat</span></label><div class="meter"><i id="lmmbas" style="background:#ff5a5a"></i></div><input type="range" id="lmbas" min="0" max="250" value="100"></div>
<div class="veld"><label for="lmmidden"><span>Midden: draaisnelheid</span></label><div class="meter"><i id="lmmmidden" style="background:#35d07f"></i></div><input type="range" id="lmmidden" min="0" max="250" value="100"></div>
<div class="veld"><label for="lmhoog"><span>Hoog: kleur</span></label><div class="meter"><i id="lmmhoog" style="background:#5aa2ff"></i></div><input type="range" id="lmhoog" min="0" max="250" value="100"></div>
<div class="veld"><label for="lmgrootte">Grootte</label><input type="range" id="lmgrootte" min="30" max="100" value="100"></div>
<p><label class="vink"><input type="checkbox" id="lmsnel"> Snel bijsturen (werkt niet op elke laser)</label></p></div>
<div class="kaart"><h2>Figuur</h2><div class="rij"><label class="vink"><input type="checkbox" id="lmwissel" checked> Wissel elke</label><select id="lmtellen"><option>8<option selected>16<option>32<option>64</select><label>tellen</label></div><div class="raster" id="lmraster" style="margin-top:10px"></div></div>
<p class="uitleg">Shows kunnen flitsen. Waarschuw gasten met epilepsie.</p></div></div></section>

<section id="instellen"><div class="kaart" id="laserkaart"><h2>Laser</h2><div class="rij"><i id="laserlamp"></i><b id="lasernaam">Niet verbonden</b><span class="uitleg" id="laseruitleg"></span><span class="vul"></span><button class="hoofd" id="laserzoek">Zoek laser</button></div><div class="rij" id="bereikrij" style="margin-top:10px" hidden><span id="bereikgroot"></span><span id="bereiktekst"></span><span class="vul"></span><button id="bereikmeet">Bereik opnieuw meten</button></div><div id="laserlijst"></div><p class="uitleg" id="laserhulp" style="margin-top:10px">Zet de laser aan en sluit de app op je telefoon: er kan maar een apparaat tegelijk verbonden zijn. Het programma onthoudt je laser. Zonder laser kun je gewoon shows maken.</p></div><p class="uitleg">Versie 43 (2 januari)</p><div class="kaart waarschuwing"><h2>Veilig gebruiken</h2><p class="uitleg" style="color:var(--tekst)">Richt nooit op of over mensen. Lijnen en golven horen met rook minstens 3 meter boven de vloer, ook achter in de zaal. De knop Laser uit is geen noodstop: bij gevaar trek je de stekker eruit.</p></div>
<div class="kaart"><h2>Projectieformaat</h2><p class="uitleg">Geldt voor alles en blijft bewaard in de laser.</p><div class="rij" style="margin-top:10px"><input type="range" class="formaat" min="10" max="100" style="width:320px"><b class="formaattekst"></b></div></div>
<div class="kaart"><h2>Geluid</h2><div class="rij"><label for="vertraging">Mijn speaker loopt achter</label><input type="number" id="vertraging" min="-1" max="3" step="0.05" value="0" style="width:88px"><label>seconden (bluetooth-speaker: vaak 0,2 tot 0,5)</label><button id="speakermeet">Meten...</button></div></div>
<div class="kaart"><h2>Show in de laser zelf</h2><p class="uitleg">Zet de figuren uit je huidige show in de laser, die ze dan zelf blijft herhalen. Maximaal 20 beelden, zonder tekst en tekeningen.</p><p><button id="inlaser">Zet in de laser...</button></p></div>
<div class="kaart"><h2>Afsluiten</h2><p class="uitleg">Zet de laser uit en stopt het programma. Het venster sluiten doet hetzelfde.</p><p><button id="afsluiten">Laser uit en afsluiten</button></p></div><div class="kaart"><h2>Van beweging naar tekst</h2><p class="uitleg">Blijft de laser hangen als er na iets bewegends tekst moet komen? Doe dan deze test van een minuut. Je ziet steeds iets bewegen en daarna een letter. Manier 1 toont A en B, manier 2 toont C en D, manier 3 toont E en F. Kies de laagste manier waarvan je beide letters goed zag; die is het snelst.</p><div class="rij" style="margin-top:10px"><button class="hoofd" id="overgangtest">Test starten</button><span>Manier:</span><span id="overgang" style="display:flex;gap:6px"></span></div></div></section>
</main>
<div id="melding" role="alert"></div><div id="menu"></div>
<dialog id="tekortdialoog" style="width:820px"><h2 style="margin-top:0">Deze beelden passen niet in de tijd</h2><p class="uitleg">De laser krijgt een beeld via bluetooth, en dat duurt soms langer dan het beeld ervoor in beeld is. Deze beelden slaat hij over. Maak het genoemde blok langer, of kies een eenvoudiger beeld.</p><div id="tekortlijst" style="max-height:50vh;overflow:auto"></div><p class="uitleg">Weghalen verandert niets aan wat je op de muur ziet: het beeld ervoor blijft dan staan, precies zoals nu.</p><div class="rij" style="margin-top:14px"><button id="tekortweg">Allemaal weghalen</button><span class="vul"></span><button onclick="this.closest('dialog').close()">Sluiten</button></div></dialog><dialog id="nuldialoog" style="width:640px"><h2 style="margin-top:0">Show klaarzetten</h2>
<div class="rij" style="margin-bottom:14px"><label class="vink"><input type="radio" name="nulsoort" value="begin" id="nulbegin"> De show begint op een vaste tijd</label><label class="vink"><input type="radio" name="nulsoort" value="nul" id="nulnul" checked> De show telt af naar 0:00</label></div>
<div class="rij" id="nulrij"><label for="nulop" style="min-width:210px">0:00 valt op de tijdlijn op</label><input type="text" id="nulop" style="width:110px"><button id="nulstreep">Bij de streep</button><button id="nultien">10 minuten</button></div>
<div class="rij" style="margin-top:10px"><label for="nultijd" id="nultijdnaam" style="min-width:210px">Moment van 0:00</label><input type="datetime-local" id="nultijd" step="1" style="width:230px"></div>
<p id="nuluitleg" style="font-size:17px;font-weight:600;margin:16px 0 4px"></p><p class="uitleg" id="nulbeeld"></p>
<p><label class="vink"><input type="checkbox" id="feest"> Feestfiguren tot de show begint</label></p>
<p class="uitleg">Laat het programma, de laptop en de laser aan staan, met de laptop aan de lader. Zet slaapstand uit. De klok van je computer bepaalt het moment, dus zorg dat die gelijk loopt. Eerst een generale? Kies hierboven een moment over een kwartier.</p>
<div class="rij" style="margin-top:14px"><button class="hoofd" id="nulstart">Klaarzetten</button><span class="vul"></span><button onclick="this.closest('dialog').close()">Annuleren</button></div></dialog><dialog id="speakerdialoog" style="width:600px"><h2 style="margin-top:0">Vertraging van je speaker</h2><p class="uitleg">Een bluetooth-speaker speelt later af dan de computer denkt. Het programma start de muziek dan precies zoveel eerder, zodat laser en geluid gelijk lopen.</p>
<div class="rij" style="margin:16px 0"><label for="speakerschuif">Speaker loopt achter</label><input type="range" id="speakerschuif" min="0" max="1" step="0.01" style="flex:1"><b id="speakertekst" style="min-width:64px;text-align:right"></b></div><p class="uitleg">Je kunt dit ook verschuiven terwijl je show speelt. Komt de laser te laat, zet hem dan lager. Komt de laser te vroeg, zet hem dan hoger.</p>
<div class="kaart" style="margin-top:14px;background:var(--vlak2)"><h2>Zelf meten</h2><p class="uitleg">Je hoort 12 tikken. Druk op de spatiebalk, of klik op de knop, precies op elke tik die je hoort. Kijk niet naar het scherm, luister alleen.</p><div class="rij" style="margin-top:12px"><button class="hoofd" id="speakerstart">Start de tikken</button><button id="speakertik" style="flex:1;padding:16px" hidden>Tik hier (spatie)</button></div><p id="speakeruitslag" style="font-weight:600;min-height:22px;margin:12px 0 0"></p></div>
<div class="rij" style="margin-top:14px;justify-content:flex-end"><button onclick="this.closest('dialog').close()">Sluiten</button></div></dialog><dialog id="gastdialoog" style="text-align:center"><canvas id="gastposter" style="height:74vh;border-radius:12px"></canvas><div class="rij" style="margin-top:12px;justify-content:center"><button class="hoofd" id="gastbewaar">Opslaan als plaatje</button><button onclick="this.closest('dialog').close()">Sluiten</button></div></dialog><dialog id="vpdialoog" style="max-width:94vw"><canvas id="vpbeeld" width="1280" height="720" style="width:min(86vw,118vh);border-radius:12px;display:block"></canvas><div class="rij" style="margin-top:12px"><button class="hoofd" id="vpspeel">Afspelen</button><input type="range" id="vpbalk" min="0" max="1000" value="0" style="flex:1" aria-label="Plek in de show"><b id="vptijd" style="min-width:110px;text-align:right"></b></div><div class="rij" style="margin-top:10px"><button id="vpopslaan">Video opslaan</button><select id="vpdeel" aria-label="Welk deel"><option value="alles">Hele show</option><option value="30">30 seconden vanaf hier</option></select><span class="uitleg vul" id="vpstand"></span><button onclick="this.closest('dialog').close()">Sluiten</button></div><p class="uitleg" style="margin-top:8px">Dit is een nabootsing. Op de muur kan een beweging net anders zijn.</p></dialog><dialog id="muziekdialoog" style="width:860px"><h2 style="margin-top:0">Muziek</h2><div id="muzieklijst"></div><p style="margin:10px 0"><label class="vink"><input type="checkbox" id="muziekmee"> Latere nummers en beelden schuiven mee als je een begintijd verandert</label></p><p class="uitleg">Nummers mogen over elkaar heen liggen: dan hoor je ze allebei. Met een fade out van het ene en een fade in van het andere nummer lopen ze vloeiend over. Je kunt dit ook op de tijdlijn slepen. Ctrl+Z maakt alles ongedaan.</p><div class="rij" style="margin-top:14px"><button class="hoofd" id="muziekerbij">Nummers toevoegen...</button><button id="muziekanders">Alles vervangen...</button><span class="vul"></span><button onclick="this.closest('dialog').close()">Sluiten</button></div></dialog><dialog id="showdialog"><h2 style="margin-top:0">Mijn shows</h2><p class="uitleg">Met Ervoor en Erna plak je een show vast aan de show die nu open staat, met de muziek erbij. Het resultaat wordt een nieuwe show; je bewaarde shows veranderen niet.</p><div class="rij" style="margin:12px 0"><button class="hoofd" id="showuit">Deze show exporteren</button><button id="showin">Show importeren...</button><span class="uitleg" style="flex-basis:100%">Exporteren maakt een bestand met de show en alle muziek erin. Op een andere computer importeer je dat bestand, of je sleept het in dit venster.</span></div><div id="showlijst" style="min-width:680px;max-height:50vh;overflow:auto"></div><p><label class="vink"><input type="checkbox" id="muziekaf"> De eerste show stopt na het laatste beeld, ook als de muziek nog doorloopt</label></p><div class="rij" style="margin-top:14px;justify-content:flex-end"><button onclick="this.closest('dialog').close()">Sluiten</button></div></dialog><dialog id="naamdialoog"><form method="dialog"><h2 style="margin-top:0">Naam en plaatje</h2><p class="uitleg">Kijk op de muur wat dit nummer laat zien, geef het een naam en klik eventueel het plaatje aan dat erop lijkt.</p><p><input type="text" id="nieuwenaam" style="width:100%" maxlength="40"></p><div id="galerij"></div><div class="rij" style="margin-top:14px;justify-content:flex-end"><button type="button" onclick="this.closest('dialog').close('nee')">Annuleren</button><button class="hoofd" value="ja">Bewaren</button></div></form></dialog>
<dialog id="songdialoog" style="width:760px"><h2 style="margin-top:0">Songtekst op de muziek</h2><div id="songinvoer"><p class="uitleg" id="songstand"></p><textarea id="songtekst" spellcheck="false" style="width:100%;height:230px;margin:10px 0" aria-label="Songtekst"></textarea>
<div class="rij"><button id="songopen">Timingbestand openen...</button><button id="songtik">Meetikken op de muziek</button><button id="songlrc">Bewaar als .lrc</button></div>
<div class="rij" style="margin-top:14px"><div class="kleuren" id="songkleur"></div><label class="vink"><input type="checkbox" id="songwissel"> Elke regel andere kleur</label><label class="vink"><input type="checkbox" id="songhoofd" checked> Hoofdletters (sneller en scherper)</label></div>
<div class="rij" style="margin-top:10px"><label class="vink"><input type="checkbox" id="songvul" checked> Vul stiltes met feestfiguren</label><label for="songvroeg">Tekst eerder tonen</label><input type="number" id="songvroeg" value="0.3" step="0.1" style="width:90px"><label>sec.</label></div>
<div class="rij" style="margin-top:10px"><label for="songeerst">Eerste regel komt in beeld op</label><input type="text" id="songeerst" style="width:90px"><button id="songstreep">Bij de streep</button><button id="songluister">Luister en klik bij de eerste regel</button></div><p class="uitleg">Loopt alles even ver achter of voor? Dan heeft je muziekbestand een ander intro dan het timingbestand. Zet de eerste regel goed, dan schuift de rest mee.</p>
<div class="rij" style="margin-top:16px;justify-content:flex-end"><button id="songdicht">Sluiten</button><button class="hoofd" id="songzet">Zet op de tijdlijn</button></div></div>
<div id="tikvak" hidden style="text-align:center"><p class="uitleg">Druk op spatie op het moment dat een regel begint. Backspace: een regel terug.</p><p id="tiknu" style="font-size:30px;margin:26px 0 8px;min-height:1.4em"></p><p id="tikstraks" style="font-size:19px;color:var(--zacht);min-height:1.5em"></p><p id="tiktel"></p><button class="hoofd" id="tikhier" style="font-size:20px;padding:16px 40px">Nu (spatie)</button><div class="rij" style="margin-top:20px;justify-content:center"><button id="tikterug">Regel terug</button><button id="tikklaar">Klaar, bewaar de tijden</button><button id="tikstop">Annuleren</button></div></div></dialog>
<dialog id="camdialoog" style="width:760px"><h2 style="margin-top:0">Foto's bij de knoppen</h2><p class="uitleg">Richt de webcam op de muur, niet in de laser: de straal kan de camera beschadigen. Maak de kamer donker en laat laptop en laser stil staan. Sleep een kader om het beeld op de muur.</p>
<div style="position:relative;margin:12px 0"><video id="cambeeld" autoplay muted playsinline style="width:100%;background:#000;border-radius:9px;display:block"></video><canvas id="camkader" style="position:absolute;inset:0;width:100%;height:100%;cursor:crosshair;touch-action:none"></canvas></div>
<div class="rij"><select id="camkeus" aria-label="Camera"></select><label class="vink"><input type="checkbox" id="camalles"> Ook knoppen die al een foto hebben</label><span class="vul"></span><button id="camzoek">Onderzoek alle figuren</button><button id="camdicht">Sluiten</button><button class="hoofd" id="camstart">Start deze pagina</button><button id="camalle"></button></div><p id="camstand" role="status" style="min-height:1.5em;margin-bottom:0"></p></dialog>
<script>
"use strict";
const $=id=>document.getElementById(id), sleutel=new URLSearchParams(location.search).get("s")||"";
/* ---- taal: alles staat in het Nederlands in de code en wordt bij het tonen vertaald ---- */
const WOORDEN=new Map(`Laserbediening|Laser Control
Tekst|Text
Tekenen|Draw
Show maken|Make a show
Instellen|Settings
Even donker|Blackout
Schermvullend|Full screen
LASER UIT (Esc)|LASER OFF (Esc)
Laseranimaties|Laser animations
Laserlijnen|Laser lines
Feest|Party
Disco boven|Overhead disco
Patronen|Patterns
Meer patronen|More patterns
Icoontjes|Icons
Vormen|Shapes
Teksten|Texts
Oud en nieuw|New Year's Eve
Aftelshow Engels|English countdown
Snelle reeksen|Fast sequences
Lijnfiguren|Line figures
Cirkelfiguren|Circle figures
Stippen|Dots
Bewegende figuren|Moving figures
Buiten|Outdoor
Mijn raster|My grid
BPM|BPM
Blijf herhalen|Keep repeating
De eerste show stopt na het laatste beeld, ook als de muziek nog doorloopt|The first show stops after its last image, even if the music goes on
Elke regel andere kleur|Different color for each line
Feestfiguren tot de show begint|Party figures until the show starts
Herhalen|Repeat
Hoofdletters (sneller en scherper)|Capitals (faster and sharper)
Klik vast op maat|Snap to beat
Klik zet plaatjes in de rij|Clicks add images to the row
Laat de computer deze reeksen spelen (trager, maar werkt ook als de laser een reeks niet snapt)|Let the computer play these sequences (slower, but works if the laser does not understand one)
Laseranimaties reageren op geluid|Laser animations react to sound
Ook knoppen die al een foto hebben|Also buttons that already have a photo
Vul stiltes met feestfiguren|Fill silences with party figures
Willekeurige volgorde|Random order
← Vorige|← Previous
Volgende →|Next →
+ Tekening|+ Drawing
Aanpassen|Adjust
Achter elkaar|In a row
Afsluiten|Quit
Alleen luisteren|Listen only
Alles op maat|Align all to beat
Alles terugzetten|Reset all
Alles vervangen...|Replace all...
Alles wissen|Clear all
Annuleren|Cancel
Automatische show|Automatic show
Begint om 0:00|Starts at 0:00
Begint op|Starts at
Bewaar als .lrc|Save as .lrc
Bewaren|Save
Beweging|Motion
Bewerken|Edit
Blijft de laser hangen als er na iets bewegends tekst moet komen? Doe dan deze test van ongeveer een minuut. Je ziet steeds iets bewegen en daarna hoort een cijfer te komen: twee keer 1, twee keer 2, tot en met 5. Klik het laagste cijfer aan dat je allebei de keren goed zag.|Does the laser get stuck when text should follow something that moves? Run this test of about a minute. Each time you see something move, then a number should appear: 1 twice, 2 twice, up to 5. Click the lowest number that you saw correctly both times.
De tijd per beeld volgt vanzelf uit de lengte van de tekst. Klik een beeld aan om het een eigen kleur, beweging of tijd te geven.|The time per image follows from the length of the text. Click an image to give it its own color, motion or time.
Druk op spatie op het moment dat een regel begint. Backspace: een regel terug.|Press space at the moment a line starts. Backspace: one line back.
Dupliceren|Duplicate
Foto's bij de knoppen|Photos on the buttons
Foto's maken met webcam...|Take photos with webcam...
Geen blok gekozen|No block selected
Geldt voor alles en blijft bewaard in de laser.|Applies to everything and stays saved in the laser.
Geluid|Sound
Grootte|Size
Hele show|Whole show
Hoogte|Height
Ik zag:|I saw:
In mijn raster|To my grid
In show|Add to show
In tweeen bij streep|Split at marker
Kies welk blok om 0:00 begint. Of open een van de aftelshows hierboven.|Choose which block starts at 0:00. Or open one of the countdown shows above.
Kijk op de muur wat dit nummer laat zien, geef het een naam en klik eventueel het plaatje aan dat erop lijkt.|Look at the wall to see what this number shows, give it a name and, if you like, click the picture that looks like it.
Klaar, bewaar de tijden|Done, save the times
Klaarzetten voor middernacht|Arm for midnight
Kleur|Color
Klik om bij de streep te zetten, of sleep naar de tijdlijn|Click to place at the marker, or drag to the timeline
Laat scrollen|Scroll
Laatste weghalen|Remove last
Laser uit en afsluiten|Laser off and quit
Leeg|Empty
Leestempo|Reading pace
Meetikken op de muziek|Tap along to the music
Met Ervoor en Erna plak je een show vast aan de show die nu open staat, met de muziek erbij. Het resultaat wordt een nieuwe show; je bewaarde shows veranderen niet.|Before and After attach a show to the one that is open now, including the music. The result is a new show; your saved shows do not change.
Mijn shows|My shows
Mijn shows...|My shows...
Mijn speaker loopt achter|My speaker lags by
Muziek|Music
Muziek kiezen...|Choose music...
Muziek weg|Remove music
Naam en plaatje|Name and picture
Nieuwe beelden komen bij de streep. Sleep blokken naar elke gewenste tijd; lege stukken zijn donker. Rechtsklik voor knippen, kopieren en plakken. Sleep over een leeg stuk om meer blokken te kiezen. Muiswiel zoomt, Shift+muiswiel schuift.|New images are placed at the marker. Drag blocks to any time you like; empty parts are dark. Right-click to cut, copy and paste. Drag over an empty part to select several blocks. The mouse wheel zooms, Shift+wheel scrolls.
Nieuwe nummers komen achter het laatste nummer. Je kunt er meer tegelijk kiezen. Je beelden blijven staan.|New songs are added after the last one. You can choose several at once. Your images stay in place.
Nog geen muziek|No music yet
Nu (spatie)|Now (space)
Nummers toevoegen...|Add songs...
Oefen de laatste 15 tellen|Rehearse the last 15 seconds
Op de maat|On the beat
Opslaan|Save
Opslaan als...|Save as...
Opslaan op dezelfde plek|Save in the same place
Plaats (tekst en tekeningen)|Position (text and drawings)
Projectieformaat|Projection size
Regel terug|One line back
Richt de webcam op de muur, niet in de laser: de straal kan de camera beschadigen. Maak de kamer donker en laat laptop en laser stil staan. Sleep een kader om het beeld op de muur.|Point the webcam at the wall, never into the laser: the beam can damage the camera. Darken the room and keep laptop and laser still. Drag a frame around the image on the wall.
Richt nooit op of over mensen. Lijnen en golven horen met rook minstens 3 meter boven de vloer, ook achter in de zaal. De knop Laser uit is geen noodstop: bij gevaar trek je de stekker eruit.|Never aim at or across people. With smoke, lines and waves must stay at least 3 meters above the floor, also at the back of the room. The Laser off button is not an emergency stop: in danger, pull the plug.
SVG openen|Open SVG
Scrollsnelheid|Scroll speed
Seconden|Seconds
seconden|seconds
Show in de laser zelf|Show in the laser itself
Shows kunnen flitsen. Waarschuw gasten met epilepsie.|Shows can flash. Warn guests with epilepsy.
Sluiten|Close
Snelheid|Speed
Songtekst op de muziek|Lyrics on the music
Songtekst...|Lyrics...
Songtekst|Lyrics
Speel deze pagina|Play this page
Speel rij|Play row
Speel vanaf streep (spatie)|Play from marker (space)
Start deze pagina|Start this page
Starten...|Start...
Stop|Stop
Tekst eerder tonen|Show text earlier by
Test starten|Start test
Tik mee (toets -)|Tap along (key -)
Timingbestand openen...|Open timing file...
Toon dit beeld|Show this image
Toon op de laser (Ctrl+Enter)|Show on the laser (Ctrl+Enter)
Toon op de laser (Enter)|Show on the laser (Enter)
Toon op laser|Show on laser
Van beweging naar tekst|From motion to text
Veilig gebruiken|Use it safely
Weer automatisch|Back to automatic
Weg|Remove
Weg (Delete)|Remove (Delete)
Wissel elke|Change every
Zet de figuren uit je huidige show in de laser, die ze dan zelf blijft herhalen. Maximaal 20 beelden, zonder tekst en tekeningen.|Puts the figures from your current show in the laser, which then keeps repeating them by itself. At most 20 images, no text or drawings.
Zet de laser uit en stopt het programma. Het venster sluiten doet hetzelfde.|Switches the laser off and stops the program. Closing the window does the same.
Zet in de laser...|Put in the laser...
Zet op de tijdlijn|Put on the timeline
Zo komt het op de muur|How it looks on the wall
duurt|lasts
eerste tel|first beat
normaal|normal
rustig|slow
snel|fast
sec.|sec.
seconden (bluetooth-speaker: vaak 0,2 tot 0,5)|seconds (bluetooth speaker: often 0.2 to 0.5)
tellen|beats
Klik een beeld aan, druk op de toets in het vakje of loop erdoor met de pijltjes.|Click an image, press the key shown in the box, or step through with the arrow keys.
Bewegende vlakken en golven voor boven de hoofden, met rook. Richt het hele beeld omhoog: nooit op of over mensen, minstens 3 meter hoog. Draaien, kantelen en omlaag schuiven staan hier uit.|Moving sheets and waves for above people's heads, with smoke. Aim the whole image upward: never at or across people, at least 3 meters high. Rotating, tilting and moving down are switched off here.
De standaardset van je laser. Zie je een nummer zonder naam? Klik het aan, kijk op de muur en geef het met een rechtsklik een naam en plaatje.|The standard set of your laser. See a number without a name? Click it, look at the wall, and right-click to give it a name and picture.
Je eigen verzameling. Rechtsklik op een vakje om het te hernoemen of weg te halen.|Your own collection. Right-click a box to rename or remove it.
Allemaal in de stijl van dust devil: de laser laat ze zelf bewegen.|All in the style of dust devil: the laser moves them by itself.
Geometrische patronen. Met Beweging en Kleur maak je er steeds iets anders van.|Geometric patterns. Use Motion and Color to make something new each time.
Alle beelden uit de lange Engelse aftelshow, los te gebruiken.|All images from the long English countdown show, to use separately.
Deze wisselen tot tien keer per seconde. Doet een reeks niets op je laser, zet dan het vinkje aan.|These change up to ten times per second. If a sequence does nothing on your laser, tick the box.
Seconden per plaatje|Seconds per image
Show openen|Open show
Show openen...|Open show...
Nieuwe lege show|New empty show
Bewaard:|Saved:
Tekst van dit blok|Text of this block
Tekst voor de laser|Text for the laser
Tijdlijn|Timeline
Zoek plaatje|Search picture
Typ je tekst. Een nieuwe regel wordt een nieuw beeld.|Type your text. A new line becomes a new image.
Zoek, bijvoorbeeld bier of maan|Search, for example beer or moon
Beeld weg, laser blijft klaar staan (Backspace)|Hide image, laser stays ready (Backspace)
Ctrl+Z of Backspace|Ctrl+Z or Backspace
Inzoomen|Zoom in
Uitzoomen|Zoom out
Klik om weg te halen|Click to remove
Ervoor|Before
Erna|After
Openen|Open
Verwijderen|Delete
Je hebt nog geen shows opgeslagen.|You have not saved any shows yet.
Knippen (Ctrl+X)|Cut (Ctrl+X)
Kopieren (Ctrl+C)|Copy (Ctrl+C)
Hier plakken|Paste here
Dupliceren (Ctrl+D)|Duplicate (Ctrl+D)
Wissen (Delete)|Delete (Delete)
In tweeen knippen|Split in two
Rek uit tot volgende blok|Stretch to next block
Begint niet meer om 0:00|No longer starts at 0:00
Plakken (Ctrl+V)|Paste (Ctrl+V)
Alles kiezen (Ctrl+A)|Select all (Ctrl+A)
Naam wijzigen|Rename
Weghalen|Remove
Kies muziek om hier de golfvorm te zien|Choose music to see the waveform here
Dubbelklik hier om een songdeel te benoemen|Double-click here to name a part of the song
Rustig|Quiet
Midden|Medium
Hard|Loud
Nummer|Song
Aftellen 10 tot 1|Count down 10 to 1
Dit vervangt je huidige show. Met Ctrl+Z kun je terug. Doorgaan?|This replaces your current show. You can go back with Ctrl+Z. Continue?
Je laatste wijzigingen zijn nog niet opgeslagen. Toch een andere show openen?|Your latest changes are not saved yet. Open another show anyway?
Je songtekst blijft staan. De lege stukken worden gevuld met figuren op de maat; andere blokken verdwijnen. Doorgaan?|Your lyrics stay. The empty parts are filled with figures on the beat; other blocks disappear. Continue?
De browser kan dit muziekbestand niet lezen. Is het een beveiligd of beschadigd bestand? Een gewone mp3, m4a of wav werkt.|The browser cannot read this music file. Is it protected or damaged? A regular mp3, m4a or wav works.
De muziek bij deze show is niet gevonden. Kies het nummer opnieuw.|The music for this show was not found. Choose the song again.
De muziek kon niet worden opgeslagen. Er is niets veranderd.|The music could not be saved. Nothing has changed.
De muziek van een van de shows is niet gevonden. Er is niets veranderd.|The music of one of the shows was not found. Nothing has changed.
De show is nog leeg.|The show is still empty.
De show staat klaar. Laat dit venster open en gebruik geen andere knoppen.|The show is armed. Keep this window open and do not use other buttons.
Deze pagina heeft al getekende voorbeelden. Kies bijvoorbeeld Laseranimaties of Bewegende figuren.|This page already has drawn previews. Choose Laser animations or Moving figures, for example.
Dit is een vast figuur van de laser. Sleep een ander figuur op deze plek.|This is a built-in figure of the laser. Drag another figure to this place.
Er loopt al een show.|A show is already running.
Het programma op de computer reageert niet. Start het opnieuw.|The program on the computer is not responding. Restart it.
In je eigen raster gezet.|Added to your own grid.
Ingebouwde figuren kennen alleen wit, rood, groen, blauw en paars.|Built-in figures only support white, red, green, blue and purple.
Je show is nog leeg. Klik onderaan beelden aan.|Your show is still empty. Click images at the bottom.
Kopieer of knip eerst een blok.|Copy or cut a block first.
Laat hier muziek of een .lrc, .srt of .vtt bestand vallen.|Drop music or an .lrc, .srt or .vtt file here.
Opgeslagen op dezelfde plek in je show.|Saved in the same place in your show.
Samen is dit langer dan 60 minuten. Dat is te lang voor een show met muziek.|Together this is longer than 60 minutes. That is too long for a show with music.
Samen is dit langer dan 60 minuten. Dat is te lang.|Together this is longer than 60 minutes. That is too long.
Shows samenvoegen...|Joining shows...
Typ eerst een tekst.|Type a text first.
Zet de streep eerst midden in een blok.|Put the marker in the middle of a block first.
Zet eerst plaatjes in de rij.|Add images to the row first.
Naam onder het vakje:|Name under the box:
Naam van je show:|Name of your show:
Nieuwe naam (leeg maken haalt het weg):|New name (empty removes it):
Naam van dit songdeel, zoals Intro of Refrein:|Name of this part, such as Intro or Chorus:
mijn tekening|my drawing
eigen tekening|own drawing
Bezig met laden...|Loading...
Dit bestand is niet te lezen|This file cannot be read
Geen contact met het programma. Start het opnieuw.|No contact with the program. Restart it.
Muziek laden...|Loading music...
Nummers samenvoegen...|Joining songs...
Regenboog werkt alleen bij scrollen.|Rainbow only works when scrolling.
Regenboog werkt alleen bij Scrollen.|Rainbow only works when scrolling.
Gestopt: de laser reageerde niet. Wat al gelukt was, is bewaard.|Stopped: the laser did not respond. What succeeded is saved.
Geef toestemming voor de camera (icoon in de adresbalk of venstertitel) en open dit opnieuw.|Allow the camera (icon in the address bar or window title) and open this again.
Geen webcam gevonden, of hij is al in gebruik door een ander programma.|No webcam found, or another program is using it.
Klaar|Ready
Dit was de laatste regel.|That was the last line.
(wacht op de eerste regel)|(waiting for the first line)
Open een timingbestand (.lrc, .srt of .vtt), of plak hier de tekst van je nummer.|Open a timing file (.lrc, .srt or .vtt), or paste the lyrics of your song here.
Deze tekst is te lang voor een beeld.|This text is too long for one image.
Teken eerst iets, of open een SVG.|Draw something first, or open an SVG.
Te veel losse lijnen voor de laser. Maak de tekening eenvoudiger.|Too many separate lines for the laser. Simplify the drawing.
Dit nummer is te kort om een show van te maken.|This song is too short to make a show from.
Verbinden...|Connecting...
Verbonden|Connected
dit apparaat is niet de laser|this device is not the laser
de laser weigert de verbinding|the laser refuses the connection
de laser gaf zijn instellingen niet door|the laser did not report its settings
de laser heeft het formaat niet overgenomen|the laser did not accept the size
verbinding verbroken|connection lost
geen antwoord. Is de laser aan en staat bluetooth op je telefoon uit?|no answer. Is the laser on, and is bluetooth on your phone off?
Test klaar. Kies bij Instellen welk cijfer je twee keer zag.|Test done. In Settings, choose the number you saw twice.
Uit-opdracht verstuurd. Controleer de muur.|Off command sent. Check the wall.
Verbinding verbroken. De laser kan nog aan staan.|Connection lost. The laser may still be on.
Geef een naam met letters of cijfers.|Enter a name with letters or digits.
Daar is de show al voorbij. Zet de streep eerder.|The show has already ended there. Move the marker earlier.
In dit bestand staat geen tekst die de laser kan tekenen.|This file has no text that the laser can draw.
Deze naam is van een aftelshow. Kies een andere naam.|This name belongs to a countdown show. Choose another name.
Deze show is niet te openen.|This show cannot be opened.
Deze foto is niet te bewaren.|This photo cannot be saved.
Kies 40 tot 220 BPM.|Choose 40 to 220 BPM.
Deze pagina is leeg.|This page is empty.
Kies eerst welk blok om 0:00 begint: klik het blok aan en dan op 'Begint om 0:00'.|First choose which block starts at 0:00: click the block, then 'Starts at 0:00'.
Deze show heeft niets in dat stuk.|This show has nothing in that part.
Donker|Dark
donker|dark
Show|Show
Rij|Row
Aftelshow|Countdown
kort, Nederlands (vanaf 1 minuut ervoor)|short, Dutch (from 1 minute before)
lang, Engels, uit de repo (vanaf 10 minuten ervoor)|long, English, from the repo (from 10 minutes before)
geen|none
eigen|own
draaien|rotate
munt|coin
kantelen|tilt
zoomen|zoom
golven|waves
rood|red
groen|green
blauw|blue
geel|yellow
cyaan|cyan
paars|purple
wit|white
regenboog|rainbow
dansende man|dancing man
draaiend figuur|rotating figure
adelaar op tak|eagle on branch
leeuw met vleugels|winged lion
tulp gaat open|tulip opens
rennende panter|running panther
paarse wervelwind|purple whirlwind
gekleurde wervelwind|colored whirlwind
draaikolk|whirlpool
wilde draaikolk|wild whirlpool
spiraal|spiral
zwevende spiraal|floating spiral
kantelende spiraal|tilting spiral
regenboogring|rainbow ring
dansende ring|dancing ring
vliegende ring|flying ring
wiebelring|wobble ring
zaagblad|saw blade
scherven|shards
scherven op reis|traveling shards
zonnester|sunstar
knipperbloem|blinking flower
bloemblad|petal
tuimelbloem|tumbling flower
bloemenmolen|flower mill
acht cirkels|eight circles
dansende cirkels|dancing circles
sterschild|star shield
muziekmunt|music coin
kloppend hart|beating heart
draaiend hart|spinning heart
pijltjeskring|ring of arrows
bogen|arcs
stralen|rays
snelle stralen|fast rays
tuimelstralen|tumbling rays
vijf stralen|five rays
ventilator|fan
windmolen|windmill
grote windmolen|big windmill
ninjaster|ninja star
ninjaster op reis|traveling ninja star
twaalfpuntster|twelve-point star
tuimelvierkant|tumbling square
draaiend vierkant|spinning square
achthoektunnel|octagon tunnel
losse balken|loose bars
zandloper|hourglass
vier blokjes|four blocks
kruislicht|cross light
ster en bloem|star and flower
molen en ster|mill and star
ring en spiraal|ring and spiral
draaiende kubus|spinning cube
zeshoektunnel|hexagon tunnel
golvend vlak|waving sheet
golvend vlak snel|waving sheet fast
rode golf|red wave
stromende kleuren|flowing colors
golf van kleuren|wave of colors
zwevend vlak|floating sheet
slang|snake
snelle slang|fast snake
rustige slang|slow snake
dansende golf|dancing wave
lopende strepen|running stripes
parelsnoer|string of pearls
golvende parels|waving pearls
rij spiralen|row of spirals
tralies|bars
golvende tralies|waving bars
blokjestrein|block train
lijn|line
golf|wave
dubbele golf|double wave
gekruiste golf|crossed wave
drie golven|three waves
twee lijnen|two lines
drie lijnen|three lines
onderbroken lijn|dashed line
zaagtand|sawtooth
waaier omhoog|fan upward
tunnel boven|tunnel above
vingers|fingers
brede vingers|wide fingers
dubbele waaier|double fan
kruisende beams|crossing beams
zoeklichten|searchlights
lichtpoort|light gate
dubbele helix|double helix
schuin vlak|slanted sheet
zeester|starfish
kleine spiraal|small spiral
vlinder|butterfly
vier punten|four points
strik|bow
vierkanten in elkaar|nested squares
driehoeken in elkaar|nested triangles
vijfhoektunnel|pentagon tunnel
regenboogtunnel|rainbow tunnel
zon|sun
dubbele zon|double sun
molen met bogen|mill with arcs
sterrenkrans|wreath of stars
ringenkrans|wreath of rings
ovalenkruis|cross of ovals
blokkenkrans|wreath of blocks
zigzagring|zigzag ring
lachen|laughing
knipoog|wink
verliefd|in love
verdrietig|sad
verbaasd|surprised
tong uit|tongue out
hart|heart
ster|star
proost|cheers
vuurwerk|fireworks
vuurpijl|rocket
twaalf uur|twelve o'clock
taart|cake
cadeau|gift
kerstboom|Christmas tree
sneeuwvlok|snowflake
muzieknoot|music note
bliksem|lightning
danser|dancer
kersen|cherries
doodshoofd|skull
luidspreker|speaker
stel|couple
mensen|people
handen|hands
oog|eye
vraagteken|question mark
uitroepteken|exclamation mark
metronoom|metronome
glitters|sparkles
vogels|birds
schater|roaring laugh
schrik|fright
rustig gezicht|calm face
duizelig|dizzy
lippen|lips
masker|mask
zonnebril|sunglasses
kroon|crown
diamant|diamond
hart met pijl|heart with arrow
kersenhart|cherry heart
hart in handen|heart in hands
glas bier|glass of beer
ballon|balloon
luchtballon|hot air balloon
doos met strik|box with bow
kaars|candle
fakkel|torch
vlam|flame
kampvuur|campfire
peper|pepper
gebakje|cupcake
bord met bestek|plate and cutlery
ijsblokje|ice cube
discobal|disco ball
dansvloer|dance floor
sambadanser|samba dancer
poserende danser|posing dancer
zanger|singer
microfoon|microphone
koptelefoon|headphones
plaat|record
draaitafels|turntables
geluidsinstallatie|sound system
drumstel|drum kit
trommel|drum
drumstokken|drumsticks
megafoon|megaphone
cassettebandje|cassette tape
publiek|crowd
omhelzing|hug
handdruk|handshake
gevouwen handen|folded hands
vredesteken|peace sign
waarschuwing|warning
niet roken|no smoking
klavertje|clover
dobbelsteen|dice
spelcomputer|game controller
dartbord|dartboard
voetbal|football
basketbal|basketball
honkbal|baseball
boksring|boxing ring
fiets|bicycle
raceauto|race car
auto|car
lage auto|lowrider
vliegtuig|airplane
papieren vliegtuig|paper plane
cruiseschip|cruise ship
stoomtrein|steam train
weg|road
anker|anchor
zwemmer|swimmer
hardloper|runner
wereldbol|globe
eiffeltoren|Eiffel Tower
klokkentoren|clock tower
tempel|temple
sprookjeskasteel|fairy-tale castle
huis|house
deur|door
slapen|sleep
maan|moon
wolk|cloud
onweerswolk|thundercloud
vallende ster|shooting star
zonsondergang|sunset
sneeuwkristal|snow crystal
palmboom|palm tree
blad|leaf
kiemplantje|seedling
toekan|toucan
leeuw|lion
vleermuis|bat
spook|ghost
skelet|skeleton
grafsteen|gravestone
spinnenweb|spider web
vleugels|wings
superheld|superhero
helm|helmet
schild|shield
sleutel|key
hangslot|padlock
vergrootglas|magnifying glass
batterij|battery
telefoon|phone
oude telefoon|old phone
televisie|television
windturbine|wind turbine
atoom|atom
oneindig|infinity
wekker|alarm clock
horloge|watch
geld|money
goudstaaf|gold bar
envelop|envelope
boek|book
afstudeerhoed|graduation cap
handtas|handbag
koffer|suitcase
ouder en kind|parent and child
puzzelhart|puzzle heart
zonsverduistering|solar eclipse
druppel|drop
theaterbord|theater sign
gluren|peeking
pijl|arrow
horizontale lijn|horizontal line
verticale lijn|vertical line
schuine lijn|diagonal line
kruis|cross
2 lijnen|2 lines
3 lijnen|3 lines
raster|grid
cirkel|circle
ovaal|oval
ringen|rings
halve cirkel|half circle
vierkant|square
rechthoek|rectangle
ruit|diamond shape
driehoek|triangle
vijfhoek|pentagon
zeshoek|hexagon
achthoek|octagon
waaier|fan shape
tekening|drawing
Verplaatsen|Move
Vrij tekenen|Free drawing
Lijn|Line
Cirkel|Circle
Rechthoek|Rectangle
Driehoek|Triangle
Zet het vinkje aan en klik plaatjes in de volgorde die je wilt.|Tick the box and click images in the order you want.
Nog leeg. Zet beelden hier neer met de knop In mijn raster, of met een rechtsklik op een vakje van een andere pagina.|Still empty. Add images with the To my grid button, or by right-clicking a box on another page.
In show zetten|Add to show
Naam en plaatje...|Name and picture...
Gelukkig nieuwjaar|Happy new year
Kies rechts een plaatje, of links gereedschap om te tekenen|Choose a picture on the right, or a tool on the left to draw
Zet de streep op een tijd en klik hieronder beelden aan, of sleep ze hierheen|Put the marker at a time and click images below, or drag them here
Alles vanaf hier kiezen|Select all from here
Er zijn geen lege stukken van 4 seconden of langer.|There are no empty parts of 4 seconds or longer.
Hier spelen|Play here
Lege stukken vullen met feestfiguren|Fill empty parts with party figures
Streep hier zetten|Put marker here
Webcamfoto weghalen|Remove webcam photo
blijft donker|stays dark
mijn show|my show
Laser zoeken...|Searching for the laser...
geen laser gevonden. Staat hij aan, en is de app op je telefoon dicht?|no laser found. Is it switched on, and is the app on your phone closed?
Laser|Laser
Niet verbonden|Not connected
Zoek laser|Search for laser
Zoek andere laser|Search for another laser
Verbind|Connect
Kies hieronder je laser.|Choose your laser below.
meer lasers gevonden. Kies er een bij Instellen.|several lasers found. Choose one in Settings.
Zet de laser aan en sluit de app op je telefoon: er kan maar een apparaat tegelijk verbonden zijn. Het programma onthoudt je laser. Zonder laser kun je gewoon shows maken.|Switch the laser on and close the app on your phone: only one device can be connected at a time. The program remembers your laser. You can make shows without a laser.
Latere nummers en beelden schuiven mee als je een begintijd verandert|Later songs and images move along when you change a start time
Vervangen...|Replace...
geen muziek|no music
Laser-instellingen|Laser settings
Je show staat klaar en stopt dan. Toch doorgaan?|Your show is armed and will be stopped. Continue anyway?
Klaarzetten voor 0:00...|Arm for midnight...
Klaarzetten voor 0:00|Arm for midnight
Klaarzetten|Arm show
0:00 valt op de tijdlijn op|Midnight on the timeline is at
Bij de streep|At the marker
10 minuten|10 minutes
Moment van 0:00|Moment of midnight
Vul in waar 0:00 op de tijdlijn valt.|Enter where midnight falls on the timeline.
Het punt 0:00 ligt buiten je show.|The midnight point is outside your show.
Dat moment is al voorbij. Kies een latere tijd.|That moment has passed. Choose a later time.
Op 0:00 is het donker.|At midnight it is dark.
Laat het programma, de laptop en de laser aan staan, met de laptop aan de lader. Zet slaapstand uit. De klok van je computer bepaalt het moment, dus zorg dat die gelijk loopt. Eerst een generale? Kies hierboven een moment over een kwartier.|Keep the program, laptop and laser on, with the laptop plugged in. Switch off sleep mode. Your computer clock sets the moment, so make sure it is correct. Want a dress rehearsal? Choose a moment 15 minutes from now above.
Deze beelden passen niet in de tijd|These images do not fit in time
De laser krijgt een beeld via bluetooth, en dat duurt soms langer dan het beeld ervoor in beeld is. Deze beelden slaat hij over. Maak het genoemde blok langer, of kies een eenvoudiger beeld.|The laser receives images over Bluetooth, and sometimes that takes longer than the previous image is shown. These images are skipped. Make the block mentioned longer, or choose a simpler image.
Weghalen verandert niets aan wat je op de muur ziet: het beeld ervoor blijft dan staan, precies zoals nu.|Removing them does not change what you see on the wall: the previous image stays on, just like now.
Allemaal weghalen|Remove all
Ga erheen|Go there
1 beeld past niet|1 image does not fit
1 beeld past niet in de tijd en wordt overgeslagen. Het staat rood op de tijdlijn.|1 image does not fit in time and is skipped. It is marked red on the timeline.
Eerste regel komt in beeld op|First line appears at
Luister en klik bij de eerste regel|Listen and click at the first line
Nu begint de eerste regel (spatie)|The first line starts now (space)
Loopt alles even ver achter of voor? Dan heeft je muziekbestand een ander intro dan het timingbestand. Zet de eerste regel goed, dan schuift de rest mee.|Is everything early or late by the same amount? Then your music file has a different intro than the timing file. Set the first line right and the rest moves along.
Met deze verschuiving valt alle tekst buiten het nummer.|With this shift, all text falls outside the song.
Manier:|Method:
Blijft de laser hangen als er na iets bewegends tekst moet komen? Doe dan deze test van een minuut. Je ziet steeds iets bewegen en daarna een letter. Manier 1 toont A en B, manier 2 toont C en D, manier 3 toont E en F. Kies de laagste manier waarvan je beide letters goed zag; die is het snelst.|Does the laser get stuck when text should follow something that moves? Run this one-minute test. Each time you see something move, then a letter. Method 1 shows A and B, method 2 shows C and D, method 3 shows E and F. Choose the lowest method that showed both letters correctly; it is the fastest.
Test klaar. Kies bij Instellen welke manier werkte.|Test done. In Settings, choose the method that worked.
Regenboog|Rainbow
Een boog die groeit, klopt of golft. Bij je show staat onder Extra ook een reeks waarin de kleuren er een voor een bij komen.|A rainbow that grows, pulses or ripples. In your show, the Extra tab also has a sequence where the colours appear one by one.
groeiende regenboog|growing rainbow
kloppende regenboog|pulsing rainbow
golvende regenboog|rippling rainbow
regenboog met wolken|rainbow with clouds
groeiende regenboog met wolken|growing rainbow with clouds
regenboog met tekst|rainbow with text
Kant-en-klare reeksjes: een klik zet alle beelden achter elkaar in je show.|Ready-made sequences: one click puts all the images in your show one after another.
Regenboog kleur voor kleur|Rainbow colour by colour
Onweer wordt regenboog|Storm to rainbow
Zonsopkomst|Sunrise
Vuurpijl|Rocket
Klok naar twaalf|Clock to midnight
2026 wordt 2027|2026 becomes 2027
Proosten|Cheers
Hart gaat kloppen|Heart starts beating
Bloem groeit|Flower grows
Ballonnen stijgen op|Balloons rising
Kaarsjes uitblazen|Blowing out candles
Cadeau gaat open|Gift opens
Smiley knipoogt|Smiley winks
Sterren verschijnen|Stars appear
Vuurwerkshow|Fireworks show
Feestmix rustig|Party mix, calm
Feestmix snel|Party mix, fast
Wervelwinden|Whirlwinds
2026 doorgestreept|2026 crossed out
regenboog kleur 1|rainbow colour 1
regenboog kleur 2|rainbow colour 2
regenboog kleur 3|rainbow colour 3
regenboog kleur 4|rainbow colour 4
regenboog kleur 5|rainbow colour 5
regenboog kleur 6|rainbow colour 6
onweer 1|storm 1
onweer 2|storm 2
onweer 3|storm 3
onweer 4|storm 4
onweer 5|storm 5
onweer 6|storm 6
onweer 7|storm 7
onweer 8|storm 8
zonsopkomst 1|sunrise 1
zonsopkomst 2|sunrise 2
zonsopkomst 3|sunrise 3
zonsopkomst 4|sunrise 4
zonsopkomst 5|sunrise 5
vuurpijl 1|rocket 1
vuurpijl 2|rocket 2
vuurpijl 3|rocket 3
vuurpijl 4|rocket 4
vuurpijl 5|rocket 5
vuurpijl 6|rocket 6
klok 1|clock 1
klok 2|clock 2
klok 3|clock 3
klok 4|clock 4
klok 5|clock 5
klok 6|clock 6
proosten 1|cheers 1
proosten 2|cheers 2
proosten 3|cheers 3
hart 1|heart 1
hart 2|heart 2
hart 3|heart 3
hart 4|heart 4
bloem 1|flower 1
bloem 2|flower 2
bloem 3|flower 3
bloem 4|flower 4
ballonnen 1|balloons 1
ballonnen 2|balloons 2
ballonnen 3|balloons 3
ballonnen 4|balloons 4
ballonnen 5|balloons 5
kaarsjes 1|candles 1
kaarsjes 2|candles 2
kaarsjes 3|candles 3
kaarsjes 4|candles 4
cadeau 1|gift 1
cadeau 2|gift 2
cadeau 3|gift 3
sterren 1|stars 1
sterren 2|stars 2
sterren 3|stars 3
sterren 4|stars 4
Emoji-parade|Emoji parade
Gezichtjes, handen, feest, eten en dieren. Rechtsklik op een emoji om hem in Mijn raster te zetten.|Faces, hands, party, food and animals. Right-click an emoji to put it in My grid.
blij|happy
huilen van het lachen|tears of joy
sterretjes in de ogen|star-struck
zoentje|kiss
gek doen|zany
feestneus|partying
engeltje|angel
duiveltje|devil
blozen|blushing
grijns|grin
ondeugend|smirk
neutraal|neutral
ogen rollen|eye roll
nadenken|thinking
stil|zipped lips
traan|tear
huilen|crying
bang|scared
schrikken|screaming
boos|angry
ontploft hoofd|mind blown
misselijk|sick
koud|cold
warm|hot
opgelucht|relieved
twee harten|two hearts
honderd|hundred
duim omhoog|thumbs up
duim omlaag|thumbs down
hand omhoog|raised hand
rockhand|rock hand
hart in de hand|heart in hand
spierballen|muscles
wijzende vinger|pointing finger
gebroken hart|broken heart
glinstering|sparkles
feestknaller|party popper
beker|trophy
medaille|medal
raket|rocket
bom|bomb
bier|beer mug
wijn|wine
koffie|coffee
frisdrank|soft drink
ijsje|ice cream
gebakken ei|fried egg
kippenpoot|drumstick
snoepje|candy
lolly|lollipop
banaan|banana
appel|apple
wortel|carrot
kat|cat
hond|dog
konijn|rabbit
beer|bear
vis|fish
vogel|bird
schildpad|turtle
slak|snail
eekhoorn|squirrel
pootafdruk|paw print
roos|rose
klavertje vier|four-leaf clover
paraplu|umbrella
gitaar|guitar
dobbelstenen|dice
volleybal|volleyball
gloeilamp|light bulb
toneelmaskers|theatre masks
Laat je show vanzelf beginnen op een vaste tijd, of precies om 0:00 aftellen tot nul.|Let your show start by itself at a set time, or count down to zero exactly at 0:00.
Show klaarzetten...|Arm show...
Show klaarzetten|Arm show
De show begint op een vaste tijd|The show starts at a set time
De show telt af naar 0:00|The show counts down to midnight
De show begint om|The show starts at
Volume|Volume
Onderzoek alle figuren|Identify all figures
Klaar: alle figuren zijn gefotografeerd.|Done: all figures have been photographed.
streep|line
schuine streep|diagonal line
korte streep|short line
korte schuine streep|short diagonal line
trap|staircase
twee strepen|two lines
twee streepjes|two dashes
drie streepjes|three dashes
zes streepjes|six dashes
acht streepjes|eight dashes
tien streepjes|ten dashes
dertien streepjes|thirteen dashes
aflopende streepjes|descending dashes
staande streep|vertical line
stippellijn|dotted line
hekje|fence
open kruis|open cross
drie stralen|three rays
plus|plus
dikke balk|thick bar
vier hoeken|four corners
molen met vijf wieken|five-blade mill
vijfpuntige ster|five-point star
achtpuntige ster|eight-point star
twaalfpuntige ster|twelve-point star
drie blokken|three blocks
rij blokjes|row of blocks
lange balk|long bar
trapje|small stairs
V-trap|V stairs
blokje|small square
twee blokjes|two squares
zigzag|zigzag
grote zigzag|big zigzag
fijne zigzag|fine zigzag
vierkante spiraal|square spiral
ring|ring
tweede ring|second ring
kleine ring|small ring
middelgrote ring|medium ring
halter|dumbbell
drie ringen|three rings
vier ringen|four rings
zes ringen|six rings
ringen in de hoeken|rings in the corners
ringenboog|arc of rings
klein rondje|tiny circle
vier ringen in een boog|four rings in an arc
onderbroken ring|broken ring
drie bogen|three arcs
vier bogen|four arcs
twee bogen|two arcs
nog twee bogen|two more arcs
dubbele boog|double arc
spiralenhalter|spiral dumbbell
drie spiralen|three spirals
spiralenboog|arc of spirals
rustige golf|gentle wave
staande golf|vertical wave
tornado|tornado
open bloem|open flower
propeller|propeller
twee sikkels|two crescents
hoge boog|high arch
staand streepje|vertical dash
stippenring|dotted ring
klein bloempje|small flower
lichtpunt|light dot
lichtpunt 2|light dot 2
korte stippenlijn|short dotted line
vier lichtpunten|four light dots
stippenlijn 1|dotted line 1
stippenlijn 2|dotted line 2
stippenlijn 3|dotted line 3
stippenlijn 4|dotted line 4
stippenlijn 5|dotted line 5
twee stippenlijnen|two dotted lines
stippentrap|dotted stairs
stippengolf|dotted wave
fijne stippengolf|fine dotted wave
losse stippenbalken|scattered dotted bars
stippenvierkant|dotted square
stippenvijfhoek|dotted pentagon
stippenveelhoek|dotted polygon
open stippenring|open dotted ring
twee stippenbogen|two dotted arcs
stippenboog|dotted arc
kwart stippenboog|quarter dotted arc
maan met bolletjes|moon with dots
twee figuurtjes|two little figures
kruipend dier|crawling animal
flamingo|flamingo
rennend dier|running animal
vogel op tak|bird on branch
kat met lange staart|cat with long tail
drie straaljagers|three jets
draak|dragon
tuimelaar|tumbler
kalender|calendar
vliegende persoon|flying person
springend dier|jumping animal
rennende vrouw|running woman
zwemmend dier|swimming animal
voorovergebogen man|bending man
wandelende cowboy|walking cowboy
vogel met veren|bird with feathers
komeet|comet
snelle auto|fast car
kwal|jellyfish
zittende man|sitting man
bloem|flower
lelie|lily
twee dieren|two animals
man met knots|man with club
muis|mouse
twee paarden|two horses
inktvis|squid
dansgroep|dance group
man met kar|man with cart
zwemmende eenden|swimming ducks
grote vogel|big bird
drie vleermuizen|three bats
stralenkrans|ring of rays
man op stoel|man on chair
poppetje met bloemen|figure with flowers
clown|clown
aap|monkey
vechter|fighter
rookkringen|smoke rings
vonk|spark
hoofd met stralen|head with rays
draaiende ketting|spinning chain
dier met hoorns|horned animal
pinguin|penguin
dansende vrouw|dancing woman
springer|jumper
lopend figuurtje|walking figure
roeier|rower
regenboogje|small rainbow
gitarist|guitarist
gitarist 2|guitarist 2
danser en gitarist|dancer and guitarist
danser 2|dancer 2
danser 3|dancer 3
gitarist 3|guitarist 3
bloem en bloempje|big and small flower
dansende ringenboog|dancing arc of rings
dikke tollende balk|thick spinning bar
draaiende sikkels|spinning crescents
draaiende stippenring|spinning dotted ring
draaiende zonnester|flipping sunstar
drie blokken op reis|three traveling blocks
dust devil|dust devil
golvende propeller|rippling propeller
kleurig bloempje|colorful small flower
kloppend bloempje|pulsing small flower
kloppende puntster|pulsing star
kloppende sikkels|pulsing crescents
paarse zwaaistraal|purple sweeping beam
pentagram|pentagram
rode zwaaistraal|red sweeping beam
snel bloempje|fast small flower
snelle balk|fast bar
snelle bloemenmolen|fast pinwheel flower
snelle ventilator|fast fan
tollend bloempje|spinning small flower
tollend blokje|spinning small square
tollend hart|spinning heart
tollend sterschild|spinning star shield
tollend trapje|spinning small stairs
tollende V-trap|spinning V stairs
tollende balk|spinning bar
tollende bloem|spinning flower
tollende boog|spinning arch
tollende grote zigzag|spinning big zigzag
tollende muzieknoot|spinning music note
tollende rij blokjes|spinning row of blocks
tollende ruit|spinning diamond
tollende zigzag|spinning zigzag
tornado op reis|traveling tornado
trapje en blokjes|stairs and blocks
tuimelend bloempje|tumbling small flower
tuimelende balk|tumbling bar
tuimelende driehoek|tumbling triangle
tuimelende ninjaster|tumbling ninja star
ventilator op reis|traveling fan
vierkante draaikolk|square whirlpool
wild golvend hart|wild rippling heart
zwaaiende straal|sweeping beam
struisvogel|ostrich
dier met gewei|animal with antlers
twee toekans|two toucans
samoerai|samurai
paddenstoel|mushroom
walvis|whale
zwemmende inktvis|swimming squid
kameel bij de piramides|camel at the pyramids
zwemmende zwanen|swimming swans
sfinx|sphinx
vogel met tak|bird with branch
bokser|boxer
dolfijn|dolphin
draaiende wereldbol|spinning globe
drie stralen omhoog|three beams rising
papegaai|parrot
klappende danser|dance and clap
lopen en draaien|walk and turn
springend figuurtje|jumping figure
lang, Nederlands (vanaf 10 minuten ervoor)|long, Dutch (from 10 minutes before)
horizon|horizon
twee horizonnen|two horizons
golvende horizon|waving horizon
ring van licht|ring of light
paarse golf|purple wave
sikkels|crescents
wervelwind|whirlwind
twee golven|two waves
boog|arch
regenbooggolf|rainbow wave
puntster|star
oliebol|oliebol
0:00 knal|0:00 burst
Muziek: sleep een nummer om het te verschuiven, ook over een ander nummer heen. Trek aan de witte blokjes voor een fade en aan het dB-getal voor het volume. Met Shift schuiven latere nummers en beelden mee.|Music: drag a song to move it, also on top of another song. Pull the white squares for a fade and the dB number for the volume. Hold Shift to move later songs and images along.
Nummers mogen over elkaar heen liggen: dan hoor je ze allebei. Met een fade out van het ene en een fade in van het andere nummer lopen ze vloeiend over. Je kunt dit ook op de tijdlijn slepen. Ctrl+Z maakt alles ongedaan.|Songs may overlap: you will hear both. Fade one song out and the other in for a smooth transition. You can also drag this on the timeline. Ctrl+Z undoes everything.
Deze nummers klinken nu een stukje tegelijk. Trek aan de witte blokjes voor een fade, of klik rechts en kies Vloeiend laten overlopen.|These songs now play together for a moment. Pull the white squares for a fade, or right-click and choose Crossfade.
Vloeiend laten overlopen|Crossfade
Fade out van 5 seconden|Fade out over 5 seconds
Fades weghalen|Remove fades
Tijden en volume invullen...|Enter times and volume...
Live muziek|Live music
geen verbinding|not connected
heel zwak|very weak
zwak|weak
redelijk|fair
goed|good
uitstekend|excellent
Bereik opnieuw meten|Measure signal again
Bereik meten...|Measuring signal...
Exporteren|Export
Deze show exporteren|Export this show
Show importeren...|Import show...
Exporteren maakt een bestand met de show en alle muziek erin. Op een andere computer importeer je dat bestand, of je sleept het in dit venster.|Export creates one file with the show and all its music. On another computer, import that file or drop it into this window.
Bestand maken...|Creating file...
Dit is geen showbestand, of het is beschadigd.|This is not a show file, or it is damaged.
Dit showbestand is te groot.|This show file is too large.
Geluid van|Sound from
Deze computer|This computer
Microfoon|Microphone
Naar de laser|Send to laser
Luistert naar het geluid van je computer|Listening to your computer's sound
Luistert met de microfoon|Listening with the microphone
Bij Deze computer vraagt de browser wat je wilt delen: kies je hele scherm en zet Ook systeemaudio delen aan. Alleen het geluid wordt gebruikt, en alles blijft op je computer. Lukt dat niet, dan luistert het programma met de microfoon.|With This computer, the browser asks what you want to share: choose your entire screen and switch on Also share system audio. Only the sound is used, and everything stays on your computer. If that fails, the program listens with the microphone.
Wat het geluid doet|What the sound does
Bas: pulseren op de maat|Bass: pulse on the beat
Midden: draaisnelheid|Mids: rotation speed
Hoog: kleur|Treble: color
Snel bijsturen (werkt niet op elke laser)|Fast updates (does not work on every laser)
Figuur|Figure
Er kwam geen computergeluid mee. Zet bij het delen Ook systeemaudio delen aan. Ik luister nu met de microfoon.|No computer sound was shared. Switch on Also share system audio when sharing. Listening with the microphone for now.
Computergeluid is niet gedeeld. Ik luister nu met de microfoon.|Computer sound was not shared. Listening with the microphone for now.
Geen microfoon gevonden.|No microphone found.
Geen toestemming voor geluid. Klik opnieuw op Start Live Mode en sta het toe.|No permission for sound. Click Start Live Mode again and allow it.
Het delen van geluid is gestopt.|Sound sharing has stopped.
Er is geen laser verbonden. Je ziet het nu alleen op het scherm.|No laser is connected. For now you only see it on screen.
Geen geluid meer van het venster.|No more sound from the window.
Dit figuur kan niet meebewegen.|This figure cannot follow the music.
Maat zoeken...|Finding the beat...
Stil|Silent
Vertraging van je speaker|Speaker delay
Een bluetooth-speaker speelt later af dan de computer denkt. Het programma start de muziek dan precies zoveel eerder, zodat laser en geluid gelijk lopen.|A Bluetooth speaker plays later than the computer thinks. The program then starts the music earlier by the same amount, so laser and sound stay in sync.
Speaker loopt achter|Speaker lags by
Je kunt dit ook verschuiven terwijl je show speelt. Komt de laser te laat, zet hem dan lager. Komt de laser te vroeg, zet hem dan hoger.|You can also change this while your show is playing. If the laser is late, lower it. If the laser is early, raise it.
Zelf meten|Measure it
Je hoort 12 tikken. Druk op de spatiebalk, of klik op de knop, precies op elke tik die je hoort. Kijk niet naar het scherm, luister alleen.|You will hear 12 clicks. Press the space bar, or click the button, exactly on each click you hear. Do not watch the screen, just listen.
Start de tikken|Start the clicks
Tik hier (spatie)|Tap here (space)
Meten...|Measure...
Luister en tik mee...|Listen and tap along...
Te weinig tikken gehoord. Probeer het nog een keer.|Not enough taps. Please try again.
Je tikken liepen te ver uiteen. Probeer het nog een keer.|Your taps varied too much. Please try again.
je computer ziet geen enkel bluetooth-apparaat. Zet bluetooth op de computer uit en weer aan.|your computer does not see any Bluetooth device. Switch Bluetooth on the computer off and on again.
bluetooth staat uit op deze computer. Zet het aan bij de instellingen van Windows.|Bluetooth is off on this computer. Switch it on in the Windows settings.
Uit|Off
klok 10|clock 10
Man met knots|Man with club
Avond|Evening
Start de avond|Start the evening
Verder met de avond|Resume the evening
Volgende|Next
Afspeellijst|Playlist
Show toevoegen|Add show
Show toevoegen...|Add show...
Figuren tussen de shows|Figures between shows
Berichten tonen tussen de shows|Show messages between shows
De lijst speelt van boven naar beneden. Een show met een vaste tijd begint precies dan: wat erboven staat vult de tijd ervoor en stopt op tijd. Wat eronder staat komt erna. Laser uit of een andere knop zet de avond op pauze.|The list plays from top to bottom. A show with a fixed time starts exactly then: everything above it fills the time before and stops in time. Everything below comes after. Laser off or any other button pauses the evening.
Bedienen met je telefoon|Control with your phone
Telefoonkoppeling aan|Phone link on
Code voor je gasten|Code for your guests
Gasten mogen berichten sturen|Guests may send messages
Groot tonen...|Show large...
Nieuwe codes|New codes
Geen netwerk gevonden. Verbind deze computer met je wifi.|No network found. Connect this computer to your wifi.
Berichten|Messages
Nog geen berichten.|No messages yet.
Opslaan als plaatje|Save as image
Voorbeeldvideo...|Preview video...
Afspelen|Play
Video opslaan|Save video
Stop de opname|Stop recording
30 seconden vanaf hier|30 seconds from here
Dit is een nabootsing. Op de muur kan een beweging net anders zijn.|This is a simulation. On the wall a movement may look slightly different.
Opnemen duurt net zo lang als het filmpje. Laat dit venster open.|Recording takes as long as the video itself. Keep this window open.
De avond staat op pauze.|The evening is paused.
De afspeellijst is klaar.|The playlist has finished.
De show met de vaste tijd staat al klaar.|The show with the fixed time is already armed.
Zet eerst shows in de lijst.|Add shows to the list first.
De lijst is leeg. Voeg hierboven shows toe.|The list is empty. Add shows above.
Oude QR-codes werken dan niet meer. Doorgaan?|Old QR codes will stop working. Continue?
De telefoonkoppeling kan niet starten. Sluit een ander venster van dit programma.|The phone link cannot start. Close other windows of this program.
Na de vorige|After the previous
Begint om|Starts at
0:00 valt om|0:00 is at
Wanneer|When
Tijd|Time
Nu spelen|Play now
Omhoog|Up
Omlaag|Down
Uit de lijst|Remove from list
niet gevonden|not found
Figuren en berichten|Figures and messages
Er speelt niets|Nothing is playing
Nog een keer|Once more
Goed|OK
Netwerk|Network
Plek in de show|Position in the show
Welk deel|Which part
Zet jouw tekst op de laser!|Put your text on the laser!
Scan de code met je camera.|Scan the code with your camera.
Je moet wel op de wifi zitten.|You need to be on the wifi.
Pauze|Pause
Scan met de camera van je telefoon. Je telefoon moet op dezelfde wifi zitten als deze computer.|Scan with your phone's camera. Your phone must be on the same wifi as this computer.
Windows vraagt een keer om toestemming. Kies dan Ja. Alleen apparaten op je eigen netwerk kunnen erbij.|Windows asks for permission once. Choose Yes. Only devices on your own network can connect.
Toegang instellen...|Set up access...
Toegang weer weghalen...|Remove access again...
Je telefoon is verbonden|Your phone is connected
Windows houdt telefoons tegen|Windows is blocking phones
Klaar om te scannen|Ready to scan
De firewall staat dicht. Klik op Toegang instellen en kies Ja.|The firewall is closed. Click Set up access and choose Yes.
Opent de pagina niet? Kijk of je telefoon op dezelfde wifi zit en niet op 4G of 5G, en niet op een gastnetwerk. Een andere virusscanner of een laptop van je werk kan het ook tegenhouden.|Does the page not open? Check that your phone is on the same wifi, not on 4G or 5G, and not on a guest network. Another virus scanner or a work laptop can also block it.
Even wachten. Vraagt Windows om toestemming, kies dan Ja.|One moment. If Windows asks for permission, choose Yes.
Let op: je laptop draait op de accu. Sluit de lader aan.|Note: your laptop is running on battery. Plug in the charger.
ILD-set|ILD set
Gekozen uit je eigen ILD-bestanden. De laser laat de meeste zelf bewegen.|Picked from your own ILD files. The laser moves most of them by itself.
`.trim().split("\n").map(r=>r.split("|"))),G={animaties:"animations",lijnen:"lines","cirkels en spiralen":"circles and spirals","grote stippen":"big dots",stippen:"dots",kerst:"Christmas",outdoor:"outdoor"};
const ZINNEN=[
[/^(animaties|lijnen|cirkels en spiralen|grote stippen|stippen|kerst|outdoor)( \d+(?: \d+)?)$/,(m,a,b)=>G[a]+b],
[/^(roos|bloem|lus|spirograaf) ([\d:]+)$/,(m,a,b)=>({roos:"rose",bloem:"flower",lus:"loop",spirograaf:"spirograph"})[a]+" "+b],
[/^(Tekst|Text): (.*) \((\S+)\)$/s,(m,a,b,c)=>`Text: ${b} (${tr(c)})`],
[/^(Effect|Figuur|Reeks|Beeld|Scroll): (.*)$/s,(m,a,b)=>({Effect:"Effect",Figuur:"Figure",Reeks:"Sequence",Beeld:"Image",Scroll:"Scroll"})[a]+": "+(a=="Scroll"?b:tr(b))],
[/^Aan: (.*?)( \(via de computer\))?$/s,(m,a,b)=>`On: ${tr(a)}${b?" (via the computer)":""}`],
[/^Versturen: (.*)$/s,(m,a)=>"Sending: "+tr(a)],
[/^(Show|Rij|Aftelshow|Op de maat \((\d+) BPM\))( [+-]?[\d:]+)?: (.*)$/s,(m,a,b,c,d)=>`${b?`On the beat (${b} BPM)`:tr(a)}${c||""}: ${tr(d)}`],
[/^Feestshow: (.*)$/,(m,a)=>"Party show: "+a],
[/^(.*) staat klaar en begint om (.*)\. Een andere knop stopt hem\.$/,(m,a,b)=>`${tr(a)} is armed and starts at ${b}. Any other button stops it.`],
[/^Figuur (\d+) van (\d+)\. Nog ongeveer (\d+) min\.$/,"Figure $1 of $2. About $3 min left."],[/^Gestopt na (\d+) figuren\.$/,"Stopped after $1 figures."],[/^Gestopt na (\d+) figuren: de laser reageerde niet\.$/,"Stopped after $1 figures: the laser did not respond."],[/^(.*) klaar\. De laser is uitgezet, controleer de muur\.$/,(m,a)=>`${tr(a)} finished. The laser is switched off, check the wall.`],[/^(.*) klaar\. Het laatste beeld blijft staan\.$/,(m,a)=>`${tr(a)} finished. The last image stays on.`],
[/^Verbinding hapert \((.*)\), opnieuw proberen\.\.\.$/,"Connection trouble ($1), trying again..."],
[/^(UIT IS NIET GELUKT, gebruik de knop op de laser\. )?Fout: (.*)$/s,(m,a,b)=>(a?"SWITCHING OFF FAILED, use the button on the laser. ":"")+"Error: "+tr(b)],
[/^type (\S+) versie (\S+) wordt niet ondersteund$/,"type $1 version $2 is not supported"],
[/^Projectieformaat van (\d+) naar (\d+)$/,"Projection size from $1 to $2"],
[/^Formaat aanpassen lukt niet: (.*)$/s,(m,a)=>"Could not change the size: "+tr(a)],
[/^Test (\d) van (\d): eerst (.*), dan hoort er een (\w) te staan$/,(m,a,b,c,d)=>`Test ${a} of ${b}: first ${tr(c)}, then you should see a ${d}`],
[/^Deze tekens kan de laser niet tekenen: (.*)$/,"The laser cannot draw these characters: $1"],
[/^Deze SVG lukt niet: (.*)$/s,(m,a)=>"This SVG does not work: "+tr(a)],
[/^Er ging iets mis \((.*)\)\.$/s,"Something went wrong ($1)."],
[/^Er zitten geen figuren of reeksen in je show\..*$/s,"There are no figures or sequences in your show. The laser cannot store text and drawings as a program."],
[/^Dit zijn (\d+) beelden en de laser kan er (\d+) bewaren\..*$/s,"These are $1 images and the laser can store $2. A sequence counts as several images."],
[/^De laser krijgt een programma van (\d+) beelden\.(?: (\d+) beelden gaan niet mee.*?\.)?(.*)$/s,(m,a,b)=>`The laser gets a program of ${a} images.${b?` ${b} images are left out (text, drawings or effects).`:""} This replaces the program in the laser. Continue?`],
[/^(.*) \(niet opgeslagen\)$/,"$1 (not saved)"],[/^Aftelshow: (.*)$/,(m,a)=>"Countdown: "+tr(a)],
[/^Eerst je wijzigingen in "(.*)" opslaan\?$/,'Save your changes in "$1" first?'],
[/^Er is al een show "(.*)"\. Vervangen\?$/,'There already is a show "$1". Replace it?'],[/^Show "(.*)" verwijderen\?$/,'Delete show "$1"?'],
[/^De show begint (.*) om ([\d:]+) en duurt (\S+)\.$/,"The show starts on $1 at $2 and lasts $3."],[/^De show begint (.*) om ([\d:]+), (\S+) voor 0:00\.$/,"The show starts on $1 at $2, $3 before midnight."],[/^De show had al moeten beginnen en springt meteen naar het goede punt\. 0:00 is op (.*) om (.*)\.$/,"The show should have started already and will jump to the right point. Midnight is on $1 at $2."],[/^Op 0:00 zie je: (.*)$/,"At midnight you see: $1"],
[/^(\d+) beelden passen niet$/,"$1 images do not fit"],[/^(\d+) beelden passen niet in de tijd en worden overgeslagen\..*$/,"$1 images do not fit in time and are skipped. They are marked red on the timeline."],[/^(\d+) beelden weggehaald\..*$/,"$1 images removed. The image before them stays on longer."],
[/^(Dit blok|Het blok ervoor) duurt (\S+) sec\. te kort$/,(m,a,b)=>`${a=="Dit blok"?"This block":"The block before it"} is ${b.replace(",",".")} sec. too short`],
[/^Bij de streep \((.*)\)$/,"At the marker ($1)"],[/^duurt ([\d:]+)$/,"lasts $1"],[/^(.*) weghalen\?$/,"Remove $1?"],[/^Gemeten: (.*) seconden\. Dit staat nu ingesteld\.$/,"Measured: $1 seconds. This is now set."],[/^Alle ontbrekende plaatjes \((\d+), ongeveer (\d+) min\.\)$/,"All missing pictures ($1, about $2 min)"],[/^Tussendoor: (.*)$/,(m,a)=>"In between: "+tr(a)],[/^Bericht: (.*)$/s,"Message: $1"],[/^Nu: (.*)$/,(m,a)=>"Now: "+tr(a)],[/^Straks: (.*)$/,"Next: $1"],[/^Avond \((\d+)\)$/,"Evening ($1)"],[/^Overgeslagen: (.*)$/,"Skipped: $1"],[/^((?:.*, )?)(nieuw|wacht op zijn beurt|nu op de muur|getoond)$/,(m,a,b)=>a+({nieuw:"new","wacht op zijn beurt":"waiting for its turn","nu op de muur":"now on the wall",getoond:"shown"})[b]],[/^.*(0:00 valt om|begint om) \d\d:\d\d, begint dus om .*$/s,m=>m.replace(/0:00 valt om/g,"0:00 is at").replace(/begint om/g,"starts at").replace(/begint dus om/g,"so it starts at")],[/^Bereik: (.*?)( \((-?\d+) dBm\))?(\. Opdrachten komen nu traag aan\.)?$/,(m,a,b,c,d)=>`Signal: ${tr(a)}${b||""}${d?". Commands are arriving slowly now.":""}`],[/^Live muziek: (.*)$/,(m,a)=>"Live music: "+tr(a)],[/^(.*) staat bij je downloads \((.*) MB\)\.$/,"$1 is in your downloads ($2 MB)."],[/^(.*) importeren\.\.\.$/,"Importing $1..."],[/^(.*) is toegevoegd aan je shows\.$/,"$1 has been added to your shows."],[/^De muziek (.*) is niet gevonden\. Kies het nummer eerst opnieuw\.$/,"The music $1 was not found. Choose the song again first."],[/^De muziek (.*) ontbreekt in dit bestand\.$/,"The music $1 is missing from this file."],[/^Niet gevonden: (.*)\. Voeg dit nummer opnieuw toe\.$/,"Not found: $1. Add this song again."],
[/^(.*) is (\S+) te lang voor deze plek\..*$/,"$1 is $2 too long for this place. OK: later songs and images move along. Cancel: the songs overlap."],[/^(.*) is vervangen door (.*)\.$/,"$1 has been replaced by $2."],[/^(.*) begint nu op (.*)\.$/,"$1 now starts at $2."],
[/^Opgeslagen als (.*)\.$/,"Saved as $1."],[/^(.*) is verwijderd\.$/,"$1 has been deleted."],[/^(.*) is weg\. Je beelden staan er nog\.$/,"$1 has been removed. Your images are still there."],
[/^(.*) is niet te lezen\. Er is niets veranderd\.$/,"$1 cannot be read. Nothing has changed."],
[/^In je show gezet op (.*)\.$/,"Added to your show at $1."],[/^(\d+) beelden in je show gezet op (.*)\.$/,"$1 images added to your show at $2."],
[/^(\d+) regels op de tijdlijn gezet, verdeeld over (\d+) beelden\.(?: (\d+) figuren vullen de stiltes\.)?(?:\nBij snelle stukken staat tekst tot (\S+) seconde eerder of later in beeld\.)?$/,(m,a,b,c,d)=>`${a} lines put on the timeline, spread over ${b} images.${c?` ${c} figures fill the silences.`:""}${d?`\nIn fast parts, text appears up to ${d.replace(",",".")} seconds earlier or later.`:""}`],
[/^(Blok|(\d+) blokken) geknipt\. Zet de streep en plak met Ctrl\+V\.$/,(m,a,b)=>`${b?b+" blocks":"Block"} cut. Place the marker and paste with Ctrl+V.`],
[/^(.*) toegevoegd\. (?:Het eerste|Het) begint op (.*)\.$/,(m,a,b)=>`${a.replaceAll(" en "," and ")} added, starting at ${b}.`],
[/^(\d+) figuren toegevoegd tussen de tekst\.$/,"$1 figures added between the text."],
[/^(.*) begint op (.*)\. Sla het resultaat op onder een nieuwe naam\.$/,"$1 starts at $2. Save the result under a new name."],
[/^(\d+) (blok is|blokken zijn) overschreven\. Met Ctrl\+Z.*$/,(m,a)=>`${a} ${a==1?"block was":"blocks were"} overwritten. Ctrl+Z brings ${a==1?"it":"them"} back.`],
[/^Show van (\d+) beelden gemaakt\..*$/,"Made a show of $1 images. Change what you like and press Play."],[/^Vanaf nu gebruikt het programma manier (\d)\.$/,"From now on the program uses method $1."],
[/^Te weinig tijd om te versturen, daarom vallen weg:\n(.*)$/s,(m,a)=>"Too little time to send, so these are left out:\n"+a.split("\n").map(tr).join("\n")],[/^Geef het blok ervoor meer seconden\.$/,"Give the block before it more seconds."],
[/^en nog (\d+)(.*)$/,"and $1 more"],
[/^Voor nummer (\d+): (.*?)\. Een ander nummer\? Zet eerst de streep daarin\. (.*)$/s,(m,a,b,c)=>`For song ${a}: ${b}. Another song? Put the marker in it first. ${tr(c)}`],
[/^(\d+) regels met tijden gevonden, van (.*) tot (.*)\.$/,"$1 lines with times found, from $2 to $3."],
[/^(\d+) regels zonder tijden\. Klik op Meetikken.*$/,"$1 lines without times. Click Tap along and mark on the music when each line starts."],[/^(\d+) regels zonder tijden\. Kies eerst.*$/,"$1 lines without times. Choose music first, then you can tap along."],
[/^(\d+)\. (.*)  \((.*) tot (.*)\)$/,"$1. $2  ($3 to $4)"],[/^(\d+) nummers \((.*)\)$/,"$1 songs ($2)"],[/^(.*) laden\.\.\.$/,"Loading $1..."],
[/^(Klaar|Gestopt): (\d+) foto's gemaakt(?:, (\d+) bleven donker)?\.$/,(m,a,b,c)=>`${a=="Klaar"?"Done":"Stopped"}: ${b} photos taken${c?`, ${c} stayed dark`:""}.`],
[/^(\d+) van (\d+): (.*)\. Nog ongeveer (\d+) min\.$/,(m,a,b,c,d)=>`${a} of ${b}: ${tr(c)}. About ${d} min. left.`],[/^(\d+) van (\d+)$/,"$1 of $2"],
[/^Je bewerkt het blok op (.*)$/,"You are editing the block at $1"],[/^Straks: (.*)$/s,"Next: $1"],
[/^De eerste 100 van (\d+)\..*$/,"The first 100 of $1. Search in English or Dutch."],[/^(\d+) gevonden\..*$/,"$1 found. They get the color you choose at the bottom."],
[/^(\d+) blokken gekozen$/,"$1 blocks selected"],[/^(\d+) blokken wissen \(Delete\)$/,"Delete $1 blocks (Delete)"],
[/^Begint over (?:(\d+) uur en )?(\d+) min (\d+) sec\.$/,(m,a,b,c)=>`Starts in ${a?a+" h ":""}${b} min ${c} sec.`],[/^Versie (\d+) .*$/,"Version $1"]];
let taalNu="en";const mist=new Set;
function tr(s){if(taalNu=="nl"||typeof s!="string")return s;const k=s.trim();if(!k)return s;let v=WOORDEN.get(k);if(v==null)for(const[re,naar]of ZINNEN)if(re.test(k)){v=k.replace(re,naar);break}if(v==null){if(/[a-z]{3}/i.test(k))mist.add(k);return s}return s.replace(k,()=>v)}
{const bron=new WeakMap,attr=["title","placeholder","aria-label"];
const knoop=n=>{if(n.parentElement?.closest("script,style,textarea"))return;const v=n.nodeValue,b=bron.get(n);const nl=b&&b.uit===v?b.nl:v,uit=tr(nl);bron.set(n,{nl,uit});if(uit!==v)n.nodeValue=uit};
const eigenschap=(e,a)=>{const v=e.getAttribute(a);if(v==null)return;const m=bron.get(e)||{},b=m[a],nl=b&&b.uit===v?b.nl:v,uit=tr(nl);m[a]={nl,uit};bron.set(e,m);if(uit!==v)e.setAttribute(a,uit)};
const boom=n=>{if(n.nodeType==3){knoop(n);return}if(n.nodeType!=1)return;for(const a of attr)eigenschap(n,a);const w=document.createTreeWalker(n,5);while(w.nextNode()){const x=w.currentNode;if(x.nodeType==3)knoop(x);else for(const a of attr)eigenschap(x,a)}};
new MutationObserver(l=>{for(const m of l){if(m.type=="childList")m.addedNodes.forEach(boom);else if(m.type=="characterData")knoop(m.target);else eigenschap(m.target,m.attributeName)}}).observe(document.documentElement,{childList:true,subtree:true,characterData:true,attributes:true,attributeFilter:attr});
window.taal=(t,bewaar=true)=>{taalNu=t;document.documentElement.lang=t;boom(document.documentElement);document.querySelectorAll("#talen button").forEach(b=>b.classList.toggle("aan",b.dataset.t==t));if(bewaar)vraag("taal",{taal:t});if(typeof S!="undefined"&&S.b)hertekenStraks()};
const teken2=CanvasRenderingContext2D.prototype.fillText;CanvasRenderingContext2D.prototype.fillText=function(s,...r){return teken2.call(this,tr(s),...r)};
for(const n of["confirm","prompt","alert"]){const o=window[n].bind(window);window[n]=(s,d)=>n=="prompt"?o(tr(s),d):o(tr(s))}
document.querySelectorAll("#talen button").forEach(b=>b.onclick=()=>{taal(b.dataset.t);b.blur()})}

const KLEUR={rood:"#ff4a3a",groen:"#35f060",blauw:"#5577ff",geel:"#ffe23a",cyaan:"#35efff",paars:"#e34dff",wit:"#ffffff"};
const NR=[null,"rood","groen","blauw","geel","cyaan","paars","wit"].map(k=>KLEUR[k]);
const TOETS="1234567890qwertyuiopasdfghjkl;zxcvbnm,./", MAX=340;
let D,S={stappen:[],muziek:null},stand={},pagina="Laseranimaties",actief=-1,tab="live";
/* Seconden tot een klaargezette show begint, of 0. */
const klaarVoor=()=>stand.show?.klaar?Math.max(0,stand.show.begin-Date.now()/1000):0;
const STOPT=new Set(["toon","speel","auto","donker","in_laser","kies_laser","overgangtest","muziek_modus","meet_bereik","zoek_laser","verbind","middernacht"]);
async function vraag(wat,data={}){
  if(STOPT.has(wat)&&klaarVoor()>1){if(wat=="verbind")return{};if(!confirm("Je show staat klaar en stopt dan. Toch doorgaan?"))throw new Error("show blijft klaarstaan")}
  let a;try{const r=await fetch("/"+wat,{method:"POST",headers:{"X-Sleutel":sleutel},body:JSON.stringify(data)});a=await r.json()}
  catch{meld("Het programma op de computer reageert niet. Start het opnieuw.",true);throw new Error("weg")}
  if(a.fout){meld(a.fout,true);throw new Error(a.fout)}return a}
addEventListener("unhandledrejection",e=>e.preventDefault());
let meldklok;function meld(t,fout){const m=$("melding");m.textContent=t;m.className=fout?"fout":"";m.style.display="block";clearTimeout(meldklok);meldklok=setTimeout(()=>m.style.display="none",fout?9000:3500)}
/* Klok in een aparte draad: loopt ook door als dit venster achter een ander venster zit. */
const klokken=new Map;let klokNr=0,klokDraad=null;try{klokDraad=new Worker(URL.createObjectURL(new Blob(["const k={};onmessage=e=>{const[n,ms,keer]=e.data;if(ms==null){clearInterval(k[n]);delete k[n]}else k[n]=keer?setTimeout(()=>postMessage(n),ms):setInterval(()=>postMessage(n),ms)}"],{type:"text/javascript"})));klokDraad.onmessage=e=>klokken.get(e.data)?.()}catch{}
function elke(ms,f){if(!klokDraad){const i=setInterval(f,ms);return()=>clearInterval(i)}const n=++klokNr;klokken.set(n,f);klokDraad.postMessage([n,ms]);return()=>{klokken.delete(n);klokDraad.postMessage([n])}}
function straks(ms,f){if(!klokDraad){setTimeout(f,ms);return}const n=++klokNr;klokken.set(n,()=>{klokken.delete(n);f()});klokDraad.postMessage([n,ms,1])}
const kopie=x=>JSON.parse(JSON.stringify(x)), klem=(v,a,b)=>Math.max(a,Math.min(b,v));

/* ---- plaatjes ---- */
let beweegt=null;setInterval(()=>{if(beweegt&&!document.hidden)hertekenStraks()},350);const fotos={},punten={};let wacht=new Map,wachtklok;
function sleutelVan(s){return s.soort=="effect"?`effect:${s.groep}:${s.nummer}`:s.soort=="figuur"?`figuur:${s.groep}:${s.nummer}`:s.soort=="reeks"||s.soort=="figuren"?`${s.soort}:${s.naam}`:null}
let nieuweNaam;function figuurNaam(s){if(!nieuweNaam){nieuweNaam=new Map;for(const p of Object.values(D.paginas))for(const x of p)if(x.soort=="figuren")nieuweNaam.set(JSON.stringify(x.beelden),x.naam)}return nieuweNaam.get(JSON.stringify(s.beelden))}
function naamVan(s){const n=D.namen[sleutelVan(s)];if(s.titel)return s.titel;if(n&&n.naam)return n.naam;if(s.soort=="figuren"){const x=figuurNaam(s);if(x)return x}if((s.soort=="figuur"||s.soort=="effect")&&D.figuurnamen[s.groep]?.[s.nummer])return D.figuurnamen[s.groep][s.nummer];if(s.tekst)return s.tekst;if(s.naam)return s.naam.replaceAll("_"," ");if(s.soort=="donker")return"donker";return`${s.groep} ${s.nummer}`}
function fotoVan(s){let u=null;const nm=D.namen[sleutelVan(s)];if(s.soort=="reeks"&&["stampede","waterhole","flock","night_hunt"].includes(s.naam)&&D.reeksbeeld?.[s.naam])s={soort:"figuren",naam:s.naam,beelden:[[...D.reeksbeeld[s.naam]]]};if(s.soort=="reeks"&&!["stampede","waterhole","flock","night_hunt"].includes(s.naam))u="reeks/"+s.naam;
  const fg={lines:"WLine",arcs:"WArc",bright_dots:"WBright",animation_a:"WAnimA",animation_b:"WAnimB"};if(s.soort=="figuren"){const b=s.beelden.find(x=>fg[x[0]]);if(b)u=`figuur/${fg[b[0]]}_${String(b[1]).padStart(3,"0")}`}
  if(s.soort=="figuur"){const g={"lijnen":"WLine","cirkels en spiralen":"WArc","grote stippen":"WBright","animaties 1":"WAnimA","animaties 2":"WAnimB"}[s.groep];if(g)u=`figuur/${g}_${String(s.nummer).padStart(3,"0")}`}
  if(s.soort=="effect"){const n=D.namen[sleutelVan(s)];if(n&&n.foto)u="foto/"+n.foto}
  const strook=!!(nm&&nm.cam);if(strook)u="cam/"+nm.cam;if(!u)return null;if(!fotos[u]){const i=new Image;i.src=`/${u}?s=${encodeURIComponent(sleutel)}`;fotos[u]={i,ok:false,strook};i.onload=()=>{fotos[u].ok=true;hertekenStraks()};}return fotos[u]}
function lijnenVan(s){if(s.punten)return s.punten;if(s.soort!="tekst")return null;const k=JSON.stringify([s.tekst,s.kleur,s.hoogte,!!s.grof]);if(punten[k])return punten[k];
  wacht.set(k,s);clearTimeout(wachtklok);wachtklok=setTimeout(async()=>{const w=[...wacht].slice(0,200);wacht=new Map;const a=await vraag("punten",{stappen:w.map(x=>x[1])});w.forEach((x,i)=>punten[x[0]]=a.punten[i]);hertekenStraks()},20);return null}
function teken(c,s,x,y,m,helder=1){ // vak met middelpunt x,y en maat m
  const f=fotoVan(s);if(f&&f.ok&&f.strook){const m6=f.i.width/6,n=beweegt===s?Math.floor(Date.now()/350)%6:2;c.drawImage(f.i,n*m6,0,m6,f.i.height,x-m/2,y-m/2,m,m);return}if(D.namen[sleutelVan(s)]?.donker){c.fillStyle="#66748a";c.textAlign="center";c.textBaseline="middle";c.font=`${Math.max(10,m/6)}px Segoe UI`;c.fillText("blijft donker",x,y);return}if(f&&f.ok){const v=f.i.width/f.i.height,b=v>1?m*Math.min(v,1.35):m;c.drawImage(f.i,x-b/2,y-b/v/2,b,b/v);return}
  const p=lijnenVan(s);if(p){const z=m/2/MAX;c.lineWidth=Math.max(1,m/70);c.lineJoin=c.lineCap="round";let open=false;
    for(let i=0;i<p.length;i++){const[a,b,k]=p[i];if(k&&i){c.beginPath();c.strokeStyle=NR[k];c.moveTo(x+p[i-1][0]*z,y-p[i-1][1]*z);c.lineTo(x+a*z,y-b*z);c.stroke()}}return}
  c.fillStyle="#7f8da0";c.textAlign="center";c.textBaseline="middle";c.font=`${Math.max(10,m/4)}px Segoe UI`;
  c.fillText(s.soort=="donker"?"donker":s.soort=="scroll"?"→ "+s.tekst.slice(0,8):s.soort=="figuren"?tr(naamVan(s)).slice(0,9):s.nummer??tr(naamVan(s)).slice(0,9),x,y)}
function vlak(cv,b,h){const r=devicePixelRatio||1;b=b||cv.clientWidth;h=h||cv.clientHeight;if(cv.width!=Math.round(b*r)||cv.height!=Math.round(h*r)){cv.width=Math.round(b*r);cv.height=Math.round(h*r)}const c=cv.getContext("2d");c.setTransform(r,0,0,r,0,0);c.clearRect(0,0,b,h);return[c,b,h]}
let hk;function hertekenStraks(){cancelAnimationFrame(hk);hk=requestAnimationFrame(()=>{document.querySelectorAll("canvas[data-stap]").forEach(schets);tekenLijn();tekenVoorbeeld()})}
function schets(cv){if(!cv.clientWidth)return;const[c,b,h]=vlak(cv);teken(c,cv.stap,b/2,h/2,Math.min(b,h)*.92)}
function plaat(s){const cv=document.createElement("canvas");cv.dataset.stap="";cv.stap=s;return cv}
function vak(s,klik,toets){const b=document.createElement("button");b.className="vak";b.style.setProperty("--soort",SOORT[s.soort][1]);b.title=naamVan(s);b.append(plaat(s));const n=document.createElement("span");n.textContent=naamVan(s);b.append(n);if(toets){const k=document.createElement("kbd");k.textContent=toets.toUpperCase();b.append(k)}b.onclick=klik;if(D.namen[sleutelVan(s)]?.cam){b.onmouseenter=()=>beweegt=s;b.onmouseleave=()=>{beweegt=null;hertekenStraks()}}return b}

/* ---- navigatie ---- */
/* Zonder laser begint het programma bij Instellen en blijft het af en toe zoeken; alles is gewoon te gebruiken. */
let zoektNog=true,laserProbeer=0;
function bereikIcoon(k,m=1){return `<svg class="bereik${k==1?" zwak":""}" viewBox="0 0 30 22" width="${30*m}" height="${22*m}" aria-hidden="true"><circle class="${k>0?"vol":""}" cx="3" cy="19" r="2.4"/>${[1,2,3,4].map(i=>`<rect class="${k>i?"vol":""}" x="${1+i*5.6}" y="${17-i*4.1}" width="4" height="${4.4+i*4.1}" rx="1.8"/>`).join("")}</svg>`}
const BEREIK=["geen verbinding","heel zwak","zwak","redelijk","goed","uitstekend"];
function toonBereik(n){const s=n.signaal||{niveau:0},k=[s.niveau,s.dbm,s.traag,taalNu,n.verbonden].join("|");if($("bereik").dataset.k==k)return;$("bereik").dataset.k=k;const t=`Bereik: ${BEREIK[s.niveau]}`;$("bereik").innerHTML=bereikIcoon(s.niveau);$("bereik").title=t;$("bereik").setAttribute("aria-label",t);$("bereikgroot").innerHTML=bereikIcoon(s.niveau,1.4);$("bereikrij").hidden=!n.verbonden;
  $("bereiktekst").textContent=`Bereik: ${BEREIK[s.niveau]}`+(s.dbm==null?"":` (${s.dbm} dBm)`)+(s.traag?". Opdrachten komen nu traag aan.":"")}
$("bereik").onclick=()=>$("laserknop").click();$("bereikmeet").onclick=()=>{if(stand.loopt){meld("Er loopt al een show.",true);return}vraag("meet_bereik")};
function toonLaser(n){toonBereik(n);volgLive(n);$("bereikmeet").disabled=n.soort=="bezig"||n.loopt;const l=n.laser,bezig=n.soort=="bezig",lijst=(l.gevonden||[]).filter(x=>!n.verbonden||x.adres!=l.adres);
  if(zoektNog&&n.verbonden){zoektNog=false;if(tab=="instellen"&&!anders)ga("live")}else if(zoektNog&&!bezig&&!n.loopt&&luisterStart==null&&!(l.gevonden?.length>1)&&Date.now()>laserProbeer){if(laserProbeer)vraag("verbind");laserProbeer=Date.now()+30000}
  $("laserlamp").className=n.verbonden?"aan":"";$("lasernaam").textContent=n.verbonden?"Verbonden":bezig?n.tekst:"Niet verbonden";$("laseruitleg").textContent=n.verbonden?`${l.naam} (${l.adres})`:n.soort=="fout"?n.tekst:"";
  $("laserzoek").disabled=bezig||n.loopt;$("laserknop").textContent=n.verbonden?"Laser-instellingen":"Zoek laser";$("laserzoek").textContent=n.verbonden?"Zoek andere laser":"Zoek laser";
  const k=JSON.stringify([lijst,bezig]);if($("laserlijst").dataset.k!=k){$("laserlijst").dataset.k=k;$("laserlijst").replaceChildren(...lijst.map(x=>{const d=document.createElement("div");d.className="rij";d.style.marginTop="10px";const b=document.createElement("span");b.style.flex=1;b.textContent=`${x.naam} (${x.adres})`;if(x.sterkte){const i=document.createElement("span");i.innerHTML=bereikIcoon(x.sterkte>=-62?5:x.sterkte>=-70?4:x.sterkte>=-78?3:x.sterkte>=-86?2:1);i.title=x.sterkte+" dBm";d.append(i)}const e=document.createElement("button");e.textContent="Verbind";e.disabled=bezig;e.onclick=()=>{stopGeluid();vraag("kies_laser",x)};d.append(b,e);return d}))}}
$("laserknop").onclick=()=>{anders=true;ga("instellen");$("laserkaart").scrollIntoView();if(!stand.verbonden&&stand.soort!="bezig"&&!stand.loopt)$("laserzoek").click()};
let anders=false;$("nav").addEventListener("click",()=>anders=true);
$("laserzoek").onclick=()=>{stopGeluid();laserProbeer=Date.now()+30000;vraag("zoek_laser")};
function ga(s){tab=s;if(s=="show"&&bewerk){bewerk=null;toonBewerk()}document.querySelectorAll("section").forEach(e=>e.classList.toggle("aan",e.id==s));document.querySelectorAll("nav button").forEach(e=>e.classList.toggle("aan",e.dataset.s==s));document.activeElement?.blur();if(s=="show")vulBieb();if(s=="tekenen")tekenVlak();if(s=="live")tekenPad();if(s=="livemuziek")vulLiveMuziek();if(s=="avond")openAvond();hertekenStraks()}
$("nav").onclick=e=>e.target.dataset.s&&ga(e.target.dataset.s);
$("uit").onclick=()=>{stopGeluid();vraag("uit")};$("donker").onclick=()=>vraag("donker");
$("schermvullend").onclick=()=>document.fullscreenElement?document.exitFullscreen():document.documentElement.requestFullscreen();
function kleurknoppen(el,namen,start,cb){el.replaceChildren(...namen.map(n=>{const b=document.createElement("button");b.title=n;b.setAttribute("aria-label",n);if(KLEUR[n])b.style.background=KLEUR[n];else{b.className="woord";b.textContent=n}b.dataset.k=n;b.onclick=()=>{el.waarde=n;el.toon();cb&&cb(n)};return b}));el.waarde=start;el.toon=()=>[...el.children].forEach(b=>b.classList.toggle("aan",b.dataset.k==el.waarde));el.toon()}

/* ---- live ---- */
const UITLEG={"ILD-set":"Gekozen uit je eigen ILD-bestanden. De laser laat de meeste zelf bewegen.","Disco boven":"Bewegende vlakken en golven voor boven de hoofden, met rook. Richt het hele beeld omhoog: nooit op of over mensen, minstens 3 meter hoog. Draaien, kantelen en omlaag schuiven staan hier uit.","Laseranimaties":"De standaardset van je laser. Zie je een nummer zonder naam? Klik het aan, kijk op de muur en geef het met een rechtsklik een naam en plaatje.","Mijn raster":"Je eigen verzameling. Rechtsklik op een vakje om het te hernoemen of weg te halen.","Feest":"Allemaal in de stijl van dust devil: de laser laat ze zelf bewegen.","Emoji":"Gezichtjes, handen, feest, eten en dieren. Rechtsklik op een emoji om hem in Mijn raster te zetten.","Regenboog":"Een boog die groeit, klopt of golft. Bij je show staat onder Extra ook een reeks waarin de kleuren er een voor een bij komen.","Extra":"Kant-en-klare reeksjes: een klik zet alle beelden achter elkaar in je show.","Patronen":"Geometrische patronen. Met Beweging en Kleur maak je er steeds iets anders van.","Aftelshow Engels":"Alle beelden uit de lange Engelse aftelshow, los te gebruiken.","Snelle reeksen":"Deze wisselen tot tien keer per seconde. Doet een reeks niets op je laser, zet dan het vinkje aan."};
window.paginaNu=()=>pagina;const paginas=()=>[...Object.keys(D.paginas),"Mijn raster"], inhoud=n=>n=="Mijn raster"?D.raster:D.paginas[n];
function vulLive(){$("paginas").replaceChildren(...paginas().map(n=>{const b=document.createElement("button");b.textContent=n;b.classList.toggle("aan",n==pagina);b.onclick=()=>{pagina=n;actief=-1;vulLive();b.blur()};return b}));
  $("paginauitleg").textContent=UITLEG[pagina]||"Klik een beeld aan, druk op de toets in het vakje of loop erdoor met de pijltjes.";$("viavak").hidden=pagina!="Snelle reeksen";
  const l=inhoud(pagina);$("raster").replaceChildren(...l.map((s,i)=>{const b=vak(s,()=>vuur(i),TOETS[i]);b.classList.toggle("aan",i==actief);b.oncontextmenu=e=>{e.preventDefault();menuVoor(e,s,i)};return b}));
  if(!l.length)$("raster").innerHTML='<p class="uitleg" style="grid-column:1/-1">Nog leeg. Zet beelden hier neer met de knop In mijn raster, of met een rechtsklik op een vakje van een andere pagina.</p>';hertekenStraks()}
function vuur(i){const s=inhoud(pagina)[i];if(!s)return;actief=i;[...$("raster").children].forEach((b,j)=>b.classList.toggle("aan",j==i));stopGeluid();vraag("toon",{stap:s,live:true,naam:naamVan(s)})}
function menuVoor(e,s,i,pagina=window.paginaNu()){const m=$("menu"),k=sleutelVan(s),knop=(t,f)=>{const b=document.createElement("button");b.textContent=t;b.onclick=()=>{m.style.display="none";f()};return b};
  const l=[knop("In show zetten",()=>voegToe([kopie(s)]))];
  if(pagina=="Mijn raster"){l.push(knop("Naam wijzigen",()=>{const n=prompt("Naam onder het vakje:",naamVan(s));if(n){s.titel=n.slice(0,40);bewaarRaster()}}),knop("Weghalen",()=>{D.raster.splice(i,1);bewaarRaster()}))}
  else{l.push(knop("In mijn raster",()=>naarRaster([kopie(s)])));if(k){l.push(knop("Naam en plaatje...",()=>noem(s,k)));if(D.namen[k]?.cam||D.namen[k]?.donker)l.push(knop("Webcamfoto weghalen",()=>{delete D.namen[k].cam;delete D.namen[k].donker;vraag("namen",{namen:D.namen});vulLive()}))}}
  m.replaceChildren(...l);m.style.display="flex";m.style.left=Math.min(e.clientX,innerWidth-200)+"px";m.style.top=Math.min(e.clientY,innerHeight-160)+"px"}
addEventListener("click",e=>{if(!$("menu").contains(e.target))$("menu").style.display="none"});
function naarRaster(l){D.raster.push(...l.map(s=>{s=kopie(s);delete s.middernacht;return s}));bewaarRaster();meld("In je eigen raster gezet.")}
function bewaarRaster(){vraag("raster",{stappen:D.raster});if(pagina=="Mijn raster")vulLive()}
function noem(s,k){const d=$("naamdialoog"),nu=D.namen[k]||{};let foto=nu.foto||null;$("nieuwenaam").value=nu.naam||"";
  $("galerij").replaceChildren(...(s.soort=="effect"?D.fotos:[]).map(n=>{const i=new Image;i.loading="lazy";i.alt="plaatje "+n;i.src=`/foto/${n}?s=${encodeURIComponent(sleutel)}`;i.classList.toggle("aan",n==foto);i.onclick=()=>{foto=foto==n?null:n;[...$("galerij").children].forEach(x=>x.classList.toggle("aan",x==i&&foto==n))};return i}));
  d.returnValue="nee";d.showModal();$("nieuwenaam").select();d.onclose=()=>{if(d.returnValue!="ja")return;D.namen[k]={...D.namen[k],naam:$("nieuwenaam").value.trim(),foto};vraag("namen",{namen:D.namen});vulLive()}}
let L={},liveklok,pijlklok;function loop(d){const n=inhoud(pagina).length;if(!n)return;const i=actief<0?0:klem(actief+d,0,n-1);actief=i;[...$("raster").children].forEach((b,j)=>b.classList.toggle("aan",j==i));$("raster").children[i].scrollIntoView({block:"nearest"});clearTimeout(pijlklok);pijlklok=setTimeout(()=>vuur(i),160)}
function liveAnders(stuur=true){clearTimeout(liveklok);$("groottetekst").textContent=L.grootte+"%";$("sneltekst").textContent=L.snelheid;liveklok=setTimeout(async()=>{await vraag("live",L);if(stuur&&actief>=0&&!stand.loopt)vraag("toon",{stap:inhoud(pagina)[actief],live:true,opnieuw:true,naam:naamVan(inhoud(pagina)[actief])})},350)}
function vulBeweging(){$("livebeweging").replaceChildren(...["eigen",...D.bewegingen].map(n=>{const b=document.createElement("button");b.textContent=n;b.classList.toggle("aan",L.beweging==n);b.onclick=()=>{L.beweging=n;vulBeweging();liveAnders()};return b}))}
$("grootte").oninput=e=>{L.grootte=+e.target.value;liveAnders()};$("snelheid").oninput=e=>{L.snelheid=+e.target.value;liveAnders()};$("mic").onchange=e=>{L.muziek=e.target.checked;liveAnders()};
function tekenPad(){const p=$("pad");if(!p.clientWidth)return;const[c,b,h]=vlak(p);c.strokeStyle="#333c49";c.beginPath();c.moveTo(b/2,0);c.lineTo(b/2,h);c.moveTo(0,h/2);c.lineTo(b,h/2);c.stroke();c.fillStyle=KLEUR.groen;c.beginPath();c.arc(b/2+L.x/MAX*b/2,h/2-L.y/MAX*h/2,7,0,7);c.fill()}
$("pad").onpointerdown=$("pad").onpointermove=e=>{if(!e.buttons)return;const r=$("pad").getBoundingClientRect();L.x=Math.round(klem((e.clientX-r.left)/r.width*2-1,-1,1)*MAX);L.y=Math.round(-klem((e.clientY-r.top)/r.height*2-1,-1,1)*MAX);tekenPad();liveAnders()};
$("herstel").onclick=()=>{Object.assign(L,{kleur:"eigen",grootte:100,beweging:"eigen",x:0,y:0,snelheid:70,muziek:false});zetLive();liveAnders()};
function zetLive(){$("grootte").value=L.grootte;$("snelheid").value=L.snelheid;$("mic").checked=L.muziek;$("livekleur").waarde=L.kleur;$("livekleur").toon();vulBeweging();tekenPad();$("groottetekst").textContent=L.grootte+"%";$("sneltekst").textContent=L.snelheid}
let tikken=[],maatnul=Date.now()/1000;const maat=nul=>vraag("maat",{bpm:+$("bpm").value,tellen:+$("tellen").value,willekeurig:$("willekeurig").checked,nul});
function tik(){const n=Date.now()/1000;if(tikken.length&&n-tikken.at(-1)>2)tikken=[];tikken=[...tikken.slice(-15),n];if(tikken.length>3){const b=60*(tikken.length-1)/(n-tikken[0]);if(b>=40&&b<=220)$("bpm").value=b.toFixed(1)}maatnul=n;maat(n)}
$("tik").onclick=tik;for(const i of["bpm","tellen","willekeurig"])$(i).onchange=()=>maat();
$("auto").onclick=async()=>{actief=-1;stopGeluid();await vraag("live",L);await maat();vraag("auto",{stappen:inhoud(pagina)})};

/* ---- webcam ---- */
let camstroom=null,kaderC=[.15,.05,.85,.95],camloopt=false;const slaap=ms=>new Promise(r=>setTimeout(r,ms));
function tekenKader(){const[c,b,h]=vlak($("camkader")),[x,y,u,v]=kaderC;c.fillStyle="#0008";c.fillRect(0,0,b,h);c.clearRect(x*b,y*h,(u-x)*b,(v-y)*h);c.strokeStyle=KLEUR.groen;c.lineWidth=2;c.strokeRect(x*b,y*h,(u-x)*b,(v-y)*h)}
$("camkader").onpointerdown=e=>{if(camloopt)return;const r=$("camkader").getBoundingClientRect(),p=q=>[klem((q.clientX-r.left)/r.width,0,1),klem((q.clientY-r.top)/r.height,0,1)],a=p(e),oud=kaderC;$("camkader").setPointerCapture(e.pointerId);$("camkader").onpointermove=q=>{const b=p(q);kaderC=[Math.min(a[0],b[0]),Math.min(a[1],b[1]),Math.max(a[0],b[0]),Math.max(a[1],b[1])];tekenKader()};$("camkader").onpointerup=()=>{$("camkader").onpointermove=$("camkader").onpointerup=null;if(kaderC[2]-kaderC[0]<.05||kaderC[3]-kaderC[1]<.05)kaderC=oud;tekenKader()}};
async function openCam(id){camstroom?.getTracks().forEach(t=>t.stop());try{camstroom=await navigator.mediaDevices.getUserMedia({video:{deviceId:id?{exact:id}:undefined,width:{ideal:1280}},audio:false})}catch(e){$("camstand").textContent=e.name=="NotAllowedError"?"Geef toestemming voor de camera (icoon in de adresbalk of venstertitel) en open dit opnieuw.":"Geen webcam gevonden, of hij is al in gebruik door een ander programma.";$("camstart").disabled=true;return}
  $("camstart").disabled=false;$("camstand").textContent="";$("cambeeld").srcObject=camstroom;await $("cambeeld").play();const l=(await navigator.mediaDevices.enumerateDevices()).filter(d=>d.kind=="videoinput"),nu=camstroom.getVideoTracks()[0].getSettings().deviceId;$("camkeus").replaceChildren(...l.map((d,i)=>{const o=document.createElement("option");o.value=d.deviceId;o.textContent=d.label||"Camera "+(i+1);o.selected=d.deviceId==nu;return o}));tekenKader()}
$("camkeus").onchange=e=>openCam(e.target.value);
$("webcam").onclick=()=>{const n=inhoud(pagina).filter(s=>sleutelVan(s)).length,z=zonderPlaatje().length;$("camalle").textContent=`Alle ontbrekende plaatjes (${z}, ongeveer ${Math.ceil(z*5.5/60)} min.)`;$("camalle").hidden=!z;$("camstart").disabled=!n;if(!n&&!z){meld("Deze pagina heeft al getekende voorbeelden. Kies bijvoorbeeld Laseranimaties of Bewegende figuren.");return}$("camdialoog").showModal();openCam()};
$("camdialoog").onclose=()=>{camloopt=false;camstroom?.getTracks().forEach(t=>t.stop());camstroom=null};$("camdicht").onclick=()=>$("camdialoog").close();
const MC=150,werk=document.createElement("canvas");werk.width=werk.height=MC;const wc=werk.getContext("2d",{willReadFrequently:true});
async function kijk(aantal){ // helderste waarde van een paar beelden, zodat ook een half getekend figuur heel wordt
  const v=$("cambeeld"),[x,y,u,w]=kaderC,B=v.videoWidth,H=v.videoHeight,bw=(u-x)*B,bh=(w-y)*H,s=Math.min(MC/bw,MC/bh);let uit=null;
  for(let i=0;i<aantal;i++){wc.fillStyle="#000";wc.fillRect(0,0,MC,MC);wc.drawImage(v,x*B,y*H,bw,bh,(MC-bw*s)/2,(MC-bh*s)/2,bw*s,bh*s);const d=wc.getImageData(0,0,MC,MC).data;if(!uit)uit=new Uint8ClampedArray(d);else for(let j=0;j<d.length;j++)if(d[j]>uit[j])uit[j]=d[j];await slaap(45)}return uit}
/* Een pagina, of alle ontbrekende plaatjes van alle paginas achter elkaar. */
const zonderPlaatje=()=>{const al=new Set;return Object.values(D.paginas).flat().filter(s=>{const k=sleutelVan(s);if(!k||al.has(k)||D.namen[k]?.cam||D.namen[k]?.donker||s.soort!="effect"&&fotoVan(s))return false;al.add(k);return true})};
$("camalle").onclick=()=>$("camstart").onclick({alle:true});
$("camstart").onclick=async e=>{if(camloopt){camloopt=false;return}camloopt=true;$("camstart").textContent="Stop";$("camalle").disabled=true;const p=pagina,l=e?.alle?zonderPlaatje():inhoud(p).filter(s=>{const k=sleutelVan(s);return k&&($("camalles").checked||!(D.namen[k]?.cam||D.namen[k]?.donker))});let goed=0,donker=0;
  try{await vraag("donker");await slaap(1800);const leeg=await kijk(6);
    for(let n=0;n<l.length&&camloopt;n++){const s=l[n],k=sleutelVan(s);$("camstand").textContent=`${n+1} van ${l.length}: ${naamVan(s)}. Nog ongeveer ${Math.ceil((l.length-n)*5.5/60)} min.`;await vraag("toon",{stap:s,naam:naamVan(s)});
      for(let i=0;i<20&&camloopt;i++){await slaap(150);const q=await(await fetch("/stand",{headers:{"X-Sleutel":sleutel}})).json();if(q.soort=="fout")throw new Error("laser");if(q.tekst=="Aan: "+naamVan(s))break}
      await slaap(1300);const strook=document.createElement("canvas");strook.width=6*MC;strook.height=MC;const c=strook.getContext("2d");let licht=0;
      for(let i=0;i<6&&camloopt;i++){const d=await kijk(4),o=c.createImageData(MC,MC);let raakt=0;for(let j=0;j<d.length;j+=4){let m=0;for(let q=0;q<3;q++){const v=Math.min(255,Math.max(0,d[j+q]-leeg[j+q]-14)*1.7);o.data[j+q]=v;m=Math.max(m,v)}o.data[j+3]=255;if(m>60)raakt++}licht=Math.max(licht,raakt);c.putImageData(o,i*MC,0);await slaap(170)}
      if(!camloopt)break;const nm=D.namen[k]={...D.namen[k]};delete nm.cam;delete nm.donker;if(licht<12){nm.donker=true;donker++}else{nm.cam=(await vraag("plaatje",{sleutel:k,foto:strook.toDataURL("image/jpeg",.85)})).cam;goed++}await vraag("namen",{namen:D.namen})}
    $("camstand").textContent=`${camloopt?"Klaar":"Gestopt"}: ${goed} foto's gemaakt${donker?`, ${donker} bleven donker`:""}.`}catch{$("camstand").textContent="Gestopt: de laser reageerde niet. Wat al gelukt was, is bewaard."}
  camloopt=false;$("camalle").disabled=false;$("camstart").textContent="Start deze pagina";vraag("donker");vulLive()};
/* Alle ingebouwde figuren een voor een, om na te gaan welk nummer op deze laser welk figuur is. */
$("camzoek").onclick=async()=>{if(camloopt)return;camloopt=true;$("camstart").textContent="Stop";$("camzoek").disabled=true;const Z=480,k=document.createElement("canvas");k.width=k.height=Z;const kc=k.getContext("2d",{willReadFrequently:true});
  const neem=async aantal=>{const v=$("cambeeld"),[x,y,u,w]=kaderC,B=v.videoWidth,H=v.videoHeight,bw=(u-x)*B,bh=(w-y)*H,s=Math.min(Z/bw,Z/bh);let uit=null;for(let i=0;i<aantal;i++){kc.fillStyle="#000";kc.fillRect(0,0,Z,Z);kc.drawImage(v,x*B,y*H,bw,bh,(Z-bw*s)/2,(Z-bh*s)/2,bw*s,bh*s);const d=kc.getImageData(0,0,Z,Z).data;if(!uit)uit=new Uint8ClampedArray(d);else for(let j=0;j<d.length;j++)if(d[j]>uit[j])uit[j]=d[j];await slaap(40)}return uit};
  let n=0,l=[];try{l=(await vraag("onderzoek",{})).lijst;await vraag("donker");await slaap(2500);const leeg=await neem(6);
    for(;n<l.length&&camloopt;n++){const[groep,nummer]=l[n],naam=`onderzoek ${groep} ${nummer}`;$("camstand").textContent=`Figuur ${n+1} van ${l.length}. Nog ongeveer ${Math.ceil((l.length-n)*2.6/60)} min.`;await vraag("onderzoek",{groep,nummer});let aan=false;
      for(let i=0;i<60&&camloopt&&!aan;i++){await slaap(80);const q=await(await fetch("/stand",{headers:{"X-Sleutel":sleutel}})).json();if(q.soort=="fout")throw new Error("laser");aan=q.tekst=="Aan: "+naam}
      if(!camloopt)break;if(!aan)throw new Error("laser");await slaap(700);const s=document.createElement("canvas");s.width=2*Z;s.height=Z;const c=s.getContext("2d");
      for(let i=0;i<2;i++){const d=await neem(5),o=c.createImageData(Z,Z);for(let j=0;j<d.length;j+=4){for(let q=0;q<3;q++)o.data[j+q]=Math.min(255,Math.max(0,d[j+q]-leeg[j+q]-12)*1.7);o.data[j+3]=255}c.putImageData(o,i*Z,0);await slaap(200)}
      await vraag("onderzoek",{groep,nummer,foto:s.toDataURL("image/jpeg",.8)})}
    $("camstand").textContent=n>=l.length?"Klaar: alle figuren zijn gefotografeerd.":`Gestopt na ${n} figuren.`}catch{$("camstand").textContent=`Gestopt na ${n} figuren: de laser reageerde niet.`}
  camloopt=false;$("camzoek").disabled=false;$("camstart").textContent="Start deze pagina";vraag("donker")};

/* ---- tekst ---- */
let tekstklok,tekstbeelden=[];
let kaarten={},kaart=-1;const kaartSleutel=(l,i)=>l[i].tekst+"#"+l.slice(0,i).filter(s=>s.tekst==l[i].tekst).length;
async function tekstvraag(scroll){const a=await vraag("tekst",{tekst:$("bericht").value,kleur:$("tekstkleur").waarde,hoogte:+$("hoogte").value,beweging:$("tekstbeweging").value,tempo:+$("tempo").value,scroll,snelheid:+$("scrollsnel").value});if(!scroll)a.stappen.forEach((s,i)=>Object.assign(s,kaarten[kaartSleutel(a.stappen,i)]||{}));return a}
function tekstAnders(){clearTimeout(tekstklok);tekstklok=setTimeout(async()=>{if(!$("bericht").value.trim()||$("tekstkleur").waarde=="regenboog"){tekstbeelden=[];kaart=-1;$("beelden").textContent=$("bericht").value.trim()?"Regenboog werkt alleen bij scrollen.":"";toonKaart();return}
  tekstbeelden=(await tekstvraag(false)).stappen;if(kaart>=tekstbeelden.length)kaart=-1;$("beelden").replaceChildren(...tekstbeelden.map((s,i)=>{const d=document.createElement("button");d.className="beeld";d.append(plaat(s),`${s.seconden} sec.`);d.onclick=()=>{kaart=kaart==i?-1:i;toonKaart();d.blur()};return d}));toonKaart();hertekenStraks()},250)}
function toonKaart(){[...$("beelden").children].forEach((d,i)=>d.classList.toggle("aan",i==kaart));const s=tekstbeelden[kaart];$("kaart").hidden=!s;if(!s)return;$("kaartnaam").textContent=s.tekst;$("kaartkleur").waarde=s.kleur;$("kaartkleur").toon();$("kaartbeweging").value=s.beweging;$("kaartsec").value=s.seconden}
function kaartAnders(w){const k=kaartSleutel(tekstbeelden,kaart);kaarten[k]={...kaarten[k],...w};tekstAnders()}
$("kaartbeweging").onchange=e=>kaartAnders({beweging:e.target.value});$("kaartsec").onchange=e=>kaartAnders({seconden:klem(+e.target.value||3,1,60)});$("kaartterug").onclick=()=>{delete kaarten[kaartSleutel(tekstbeelden,kaart)];tekstAnders()};$("kaarttoon").onclick=()=>{stopGeluid();vraag("toon",{stap:tekstbeelden[kaart]})};
for(const i of["bericht","hoogte","tempo","tekstbeweging"])$(i).addEventListener("input",tekstAnders);
async function toonTekst(scroll){const l=(await tekstvraag(scroll)).stappen;stopGeluid();if(l.length==1)vraag("toon",{stap:l[0]});else speelLos(l,"Tekst",$("herhaaltekst").checked)}
async function speelLos(stappen,titel,herhalen){const a=await vraag("speel",{stappen,titel,herhalen,vanaf:0});losseShow=true;meldVervallen(a)}
function meldVervallen(a){if(a.vervallen&&a.vervallen.length)meld("Te weinig tijd om te versturen, daarom vallen weg:\n"+a.vervallen.slice(0,8).join("\n")+"\nGeef het blok ervoor meer seconden.",true)}
$("toontekst").onclick=()=>toonTekst(false);$("scrolltekst").onclick=()=>toonTekst(true);
$("tekstinshow").onclick=async()=>voegToe((await tekstvraag(false)).stappen);$("tekstinraster").onclick=async()=>naarRaster((await tekstvraag(false)).stappen);

/* ---- tekenen ---- */
// Elk voorwerp is een lijst lijnen [kleur, punten]; een plaatje is dus een geheel dat je kunt verplaatsen.
let vw=[],kies=-1,terugLijst=[],verderLijst=[],muis="kies",anker=null,greep=null,zweef=-1,rij=[],pal="iconen";const KNR={rood:1,groen:2,blauw:3,geel:4,cyaan:5,paars:6,wit:7};
const GEREEDSCHAP={kies:"Verplaatsen",vrij:"Vrij tekenen",lijn:"Lijn",cirkel:"Cirkel",rechthoek:"Rechthoek",driehoek:"Driehoek",weg:"Weghalen"};
function zetMuis(n){muis=n;zweef=-1;if(n!="kies")kies=-1;[...$("gereedschap").children].forEach(x=>x.classList.toggle("aan",x.dataset.n==n));tekenVlak()}
$("gereedschap").replaceChildren(...Object.entries(GEREEDSCHAP).map(([n,t])=>{const b=document.createElement("button");b.textContent=t;b.dataset.n=n;b.classList.toggle("aan",n==muis);b.onclick=()=>{zetMuis(n);b.blur()};return b}));
function schaal(){const c=$("tekenvlak"),b=c.clientWidth,h=c.clientHeight;return[b/2,h/2,Math.min(b,h)/2/MAX]}
function kader(o){let a=1e9,b=1e9,c=-1e9,d=-1e9;for(const[,p]of o)for(const[x,y]of p){a=Math.min(a,x);b=Math.min(b,y);c=Math.max(c,x);d=Math.max(d,y)}return[a,b,c,d]}
const PAD=14;
function tekenVlak(){const cv=$("tekenvlak");if(!cv.clientWidth)return;const[c]=vlak(cv),[mx,my,z]=schaal(),X=x=>mx+x*z,Y=y=>my-y*z;c.strokeStyle="#222a35";c.strokeRect(X(-MAX)+.5,Y(MAX)+.5,2*MAX*z-1,2*MAX*z-1);c.beginPath();c.moveTo(mx,Y(MAX));c.lineTo(mx,Y(-MAX));c.moveTo(X(-MAX),my);c.lineTo(X(MAX),my);c.stroke();c.lineJoin=c.lineCap="round";
  if(!vw.length){c.fillStyle="#728095";c.textAlign="center";c.font="16px Segoe UI";c.fillText("Kies rechts een plaatje, of links gereedschap om te tekenen",mx,my-20)}
  vw.forEach((o,i)=>{c.lineWidth=i==zweef?5:2.5;for(const[k,p]of o){c.strokeStyle=i==zweef&&muis=="weg"?KLEUR.rood:NR[k];c.beginPath();p.forEach(([x,y],j)=>j?c.lineTo(X(x),Y(y)):c.moveTo(X(x),Y(y)));c.stroke()}});
  if(vw[kies]){const[a,b,d,e]=kader(vw[kies]);c.lineWidth=1;c.setLineDash([5,4]);c.strokeStyle="#9fc4ff";c.strokeRect(X(a)-PAD,Y(e)-PAD,(d-a)*z+2*PAD,(e-b)*z+2*PAD);c.setLineDash([]);c.fillStyle="#9fc4ff";c.fillRect(X(d)+PAD-6,Y(b)+PAD-6,12,12);c.beginPath();c.arc(X((a+d)/2),Y(e)-PAD-18,7,0,7);c.fill();c.beginPath();c.moveTo(X((a+d)/2),Y(e)-PAD-11);c.lineTo(X((a+d)/2),Y(e)-PAD);c.stroke()}
  $("terug").disabled=!terugLijst.length;$("verder").disabled=!verderLijst.length;$("dubbel").disabled=$("voorwerpweg").disabled=!vw[kies]}
function onthoud(){terugLijst=[...terugLijst.slice(-99),kopie(vw)];verderLijst=[]}
function vorige(){if(!terugLijst.length)return;verderLijst.push(kopie(vw));vw=terugLijst.pop();kies=-1;tekenVlak()}
function volgende(){if(!verderLijst.length)return;terugLijst.push(kopie(vw));vw=verderLijst.pop();kies=-1;tekenVlak()}
$("terug").onclick=vorige;$("verder").onclick=volgende;$("wis").onclick=()=>{if(vw.length){onthoud();vw=[];kies=-1;tekenVlak()}};
function voorwerpWeg(i=kies){if(!vw[i])return;onthoud();vw.splice(i,1);kies=zweef=-1;tekenVlak()}$("voorwerpweg").onclick=()=>voorwerpWeg();
function dubbel(){if(!vw[kies])return;onthoud();const o=kopie(vw[kies]);vw.push(o);kies=vw.length-1;schuif(o,30,-30);tekenVlak()}$("dubbel").onclick=dubbel;
function schuif(o,dx,dy){const[a,b,c,d]=kader(o);dx=klem(dx,-MAX-a,MAX-c);dy=klem(dy,-MAX-b,MAX-d);for(const[,p]of o)for(const q of p){q[0]+=dx;q[1]+=dy}}
function plek(e,vrij){const r=$("tekenvlak").getBoundingClientRect(),[mx,my,z]=schaal(),x=(e.clientX-r.left-mx)/z,y=(my-(e.clientY-r.top))/z;return vrij?[x,y]:[klem(x,-MAX,MAX),klem(y,-MAX,MAX)]}
function raak([x,y]){const z=schaal()[2];let best=-1,af=12/z;vw.forEach((o,i)=>{for(const[,l]of o)for(let j=1;j<l.length;j++){const[a,b]=l[j-1],[c,d]=l[j],q=(c-a)**2+(d-b)**2,t=q?klem(((x-a)*(c-a)+(y-b)*(d-b))/q,0,1):0,w=Math.hypot(x-a-t*(c-a),y-b-t*(d-b));if(w<=af){af=w;best=i}}});
  if(best<0){let g=1e12;vw.forEach((o,i)=>{const[a,b,c,d]=kader(o),m=(c-a)*(d-b);if(x>=a&&x<=c&&y>=b&&y<=d&&m<g){g=m;best=i}})}return best}
function grepen([x,y]){if(!vw[kies])return null;const[a,b,c,d]=kader(vw[kies]),z=schaal()[2],p=PAD/z,n=(u,v)=>Math.hypot(x-u,y-v)*z<14;return n(c+p,b-p)?"maat":n((a+c)/2,d+p+18/z)?"draai":null}
function vorm([x1,y1],[x2,y2]){if(muis=="lijn"){if(Math.abs(y2-y1)<.08*Math.abs(x2-x1))y2=y1;else if(Math.abs(x2-x1)<.08*Math.abs(y2-y1))x2=x1;return[[x1,y1],[x2,y2]]}
  if(muis=="rechthoek")return[[x1,y1],[x2,y1],[x2,y2],[x1,y2],[x1,y1]];if(muis=="driehoek")return[[x1,y2],[(x1+x2)/2,y1],[x2,y2],[x1,y2]];
  let a=Math.abs(x2-x1)/2,b=Math.abs(y2-y1)/2;if(Math.abs(a-b)<.12*Math.max(a,b))a=b=(a+b)/2;return Array.from({length:41},(_,i)=>[(x1+x2)/2+a*Math.cos(i*Math.PI/20),(y1+y2)/2+b*Math.sin(i*Math.PI/20)])}
$("tekenvlak").onpointerdown=e=>{if(e.button)return;$("tekenvlak").setPointerCapture(e.pointerId);const p=plek(e,true);
  if(muis=="weg"){const i=raak(p);if(i>=0)voorwerpWeg(i);return}
  if(muis=="kies"){const g=grepen(p);if(!g)kies=raak(p);if(vw[kies])greep={soort:g||"schuif",van:p,oud:kopie(vw[kies]),voor:kopie(vw),bewogen:false};tekenVlak();return}
  onthoud();anker=plek(e);vw.push([[KNR[$("penkleur").waarde],[anker]]])};
$("tekenvlak").onpointermove=e=>{const p=plek(e,true);
  if(greep){const o=kopie(greep.oud),[a,b,c,d]=kader(o);if(Math.hypot(p[0]-greep.van[0],p[1]-greep.van[1])<3&&!greep.bewogen)return;greep.bewogen=true;
    if(greep.soort=="schuif")schuif(o,p[0]-greep.van[0],p[1]-greep.van[1]);
    else if(greep.soort=="maat"){const s0=Math.max(1,Math.hypot(greep.van[0]-a,greep.van[1]-d)),max=Math.min((MAX-a)/Math.max(1,c-a),(d+MAX)/Math.max(1,d-b)),s=klem(Math.hypot(p[0]-a,p[1]-d)/s0,.05,max);for(const[,l]of o)for(const q of l){q[0]=a+(q[0]-a)*s;q[1]=d+(q[1]-d)*s}}
    else{const mx=(a+c)/2,my=(b+d)/2;let h=Math.atan2(p[1]-my,p[0]-mx)-Math.PI/2;const v=Math.PI/12;if(!e.shiftKey&&Math.abs(h/v-Math.round(h/v))<.2)h=Math.round(h/v)*v;const C=Math.cos(h),S2=Math.sin(h);for(const[,l]of o)for(const q of l){const x=q[0]-mx,y=q[1]-my;q[0]=mx+x*C-y*S2;q[1]=my+x*S2+y*C}const k=kader(o),f=Math.min(1,2*MAX/(k[2]-k[0]),2*MAX/(k[3]-k[1]));if(f<1)for(const[,l]of o)for(const q of l){q[0]=mx+(q[0]-mx)*f;q[1]=my+(q[1]-my)*f}schuif(o,0,0)}
    vw[kies]=o;tekenVlak();return}
  if(anker){const l=vw.at(-1)[0],q=plek(e);if(muis=="vrij")l[1].push(q);else l[1]=vorm(anker,q);tekenVlak();return}
  const g=muis=="kies"?grepen(p):null,i=muis=="kies"||muis=="weg"?raak(p):-1;$("tekenvlak").style.cursor=g=="maat"?"nwse-resize":g=="draai"?"grab":i>=0?(muis=="weg"?"pointer":"move"):"default";if(i!=zweef){zweef=i;tekenVlak()}};
$("tekenvlak").onpointerup=$("tekenvlak").onpointercancel=()=>{if(greep){if(greep.bewogen){terugLijst=[...terugLijst.slice(-99),greep.voor];verderLijst=[]}greep=null}if(anker){if(vw.at(-1)[0][1].length<2){vw.pop();terugLijst.pop()}anker=null}tekenVlak()};
function naarLijnen(p){const u=[];for(const[x,y,k]of p){if(!k)u.push([0,[[x,y]]]);else if(u.length&&(!u.at(-1)[0]||u.at(-1)[0]==k)){u.at(-1)[0]=k;u.at(-1)[1].push([x,y])}else u.push([k,[u.length?u.at(-1)[1].at(-1):[x,y],[x,y]]])}return u.filter(l=>l[0]&&l[1].length>1)}
function zetNeer(o){ // eerste plaatje groot, volgende kleiner op een vrije plek
  onthoud();if(vw.length){const[a,b,c,d]=kader(o),s=240/Math.max(c-a,d-b,1),mx=(a+c)/2,my=(b+d)/2;for(const[,l]of o)for(const q of l){q[0]=(q[0]-mx)*s;q[1]=(q[1]-my)*s}
    let best=[0,0],veel=-1;for(const x of[-200,0,200])for(const y of[200,0,-200]){let af=1e9;for(const v of vw)for(const[,l]of v)for(const q of l)af=Math.min(af,Math.hypot(q[0]-x,q[1]-y));if(af>veel){veel=af;best=[x,y]}}schuif(o,...best)}
  vw.push(o);zetMuis("kies");kies=vw.length-1;tekenVlak()}
const LEUK="beer wine martini champagne party-popper cake cake-slice gift crown trophy medal rocket ghost skull bot dog cat rabbit bird fish squirrel turtle snail panda paw-print flame zap star moon sun cloud snowflake rainbow tree-pine tree-palm flower rose heart smile laugh angry frown music guitar piano drum mic speaker headphones disc-3 gamepad dices puzzle pizza ice-cream-cone popcorn candy cherry apple banana coffee plane car bike train-front ship sailboat tent castle house key gem coins bell clock hourglass umbrella anchor globe bomb sword shield wand-sparkles eye hand thumbs-up infinity".split(" ");
let lucide=null;
async function haalLucide(){const d=await(await fetch("/lucide",{headers:{"X-Sleutel":sleutel}})).json();if(!d.iconen)return;const m=new Map(d.iconen.map(x=>[x[0],x]));lucide={woorden:d.woorden,lijst:[...LEUK.filter(n=>m.has(n)).map(n=>m.get(n)),...d.iconen.filter(x=>!LEUK.includes(x[0]))]};$("pallucide").hidden=false;$("pallucide").textContent=`Lucide (${d.iconen.length})`}
function zoekLucide(z){if(!z)return lucide.lijst;const t=[z];for(const[n,e]of Object.entries(lucide.woorden))if(n==z||(z.length>2&&n.startsWith(z)))t.push(...e.split(","));const s=lucide.lijst.map(x=>{let p=0;for(const w of t){const delen=x[0].split("-");if(x[0]==w)p=Math.max(p,4);else if(delen.includes(w))p=Math.max(p,3);else if(x[0].includes(w))p=Math.max(p,w.length>2?2:0);else if((" "+x[1]+" ").includes(" "+w+" "))p=Math.max(p,1)}return[p,x]}).filter(x=>x[0]);return s.sort((a,b)=>b[0]-a[0]).map(x=>x[1])}
const lucideStap=x=>{const k=KNR[$("penkleur").waarde];return{soort:"tekening",naam:x[0],kanalen:{},seconden:5,punten:x[2].flatMap(l=>{const u=[];for(let i=0;i<l.length;i+=2)u.push([l[i],l[i+1],i?k:0,0]);return u})}};
function vulPalet(){for(const[i,p]of[["palicoon","iconen"],["palvorm","vormen"],["pallucide","lucide"]])$(i).classList.toggle("aan",pal==p);const z=$("zoek").value.trim().toLowerCase();let l,n;
  if(pal=="lucide"){const a=zoekLucide(z);n=a.length;l=a.slice(0,100).map(lucideStap)}else{l=D[pal].filter(s=>!z||s.naam.toLowerCase().includes(z));n=l.length}
  $("paluitleg").textContent=pal!="lucide"?"":n>100?`De eerste 100 van ${n}. Zoek in het Nederlands of Engels.`:n?`${n} gevonden. Ze krijgen de kleur die je onderaan kiest.`:"";
  $("palet").replaceChildren(...l.map(s=>{const b=vak(s,()=>{b.blur();if($("inrij").checked){rij.push(kopie(s));toonRij()}else zetNeer(naarLijnen(kopie(s.punten)))});return b}));if(!l.length)$("palet").innerHTML='<p class="uitleg" style="grid-column:1/-1">Niets gevonden. Probeer een ander woord.</p>';hertekenStraks()}
let zoekklok;$("zoek").oninput=()=>{clearTimeout(zoekklok);zoekklok=setTimeout(vulPalet,150)};$("palicoon").onclick=()=>{pal="iconen";vulPalet()};$("palvorm").onclick=()=>{pal="vormen";vulPalet()};$("pallucide").onclick=()=>{pal="lucide";vulPalet()};
const tekening=async()=>(await vraag("tekening",{lijnen:vw.flat(),beweging:$("tekenbeweging").value})).stap;
const toonTekening=async()=>{const s=await tekening();stopGeluid();vraag("toon",{stap:s})};$("toontekening").onclick=toonTekening;
$("tekeninginshow").onclick=async()=>voegToe([await tekening()]);$("tekeninginraster").onclick=async()=>{const s=await tekening(),n=prompt("Naam onder het vakje:","mijn tekening");if(n){s.titel=n.slice(0,40);naarRaster([s])}};
$("svg").onclick=()=>kiesBestand(".svg",async f=>{const a=await vraag("svg",{svg:await f.text(),kleur:$("penkleur").waarde});zetNeer(a.lijnen)});
function kiesBestand(soort,cb,meer){const i=document.createElement("input");i.type="file";i.accept=soort;i.multiple=!!meer;i.onchange=()=>i.files[0]&&cb(meer?[...i.files]:i.files[0]);i.click()}
function toonRij(){$("rijtje").replaceChildren(...rij.map((s,i)=>{const c=plaat(s);c.title="Klik om weg te halen";c.onclick=()=>{rij.splice(i,1);toonRij()};return c}));if(!rij.length)$("rijtje").innerHTML='<span class="uitleg">Zet het vinkje aan en klik plaatjes in de volgorde die je wilt.</span>';hertekenStraks()}
const rijStappen=()=>{if(!rij.length){meld("Zet eerst plaatjes in de rij.",true);throw new Error}return rij.map(s=>({...kopie(s),seconden:klem(+$("rijsec").value||3,2,60)}))};
$("speelrij").onclick=()=>{stopGeluid();speelLos(rijStappen(),"Rij",true)};$("rijleeg").onclick=()=>{rij=[];toonRij()};$("rijinshow").onclick=()=>voegToe(rijStappen());$("rijtekening").onclick=async()=>{rij.push(await tekening());toonRij()};

/* ---- show: gegevens ---- */
// Elk blok heeft een eigen begintijd t. Lege plekken zijn donker; de server krijgt een gewone rij stappen.
let gekozen=new Set,streep=0,zoom=24,showOud=[],showVerder=[],bewaarklok,losseShow=false,bewerk=null,plakbord=[];
S.b=[];
const eind=b=>b.t+b.seconden,duur=()=>S.b.reduce((m,b)=>Math.max(m,eind(b)),0),eerste=()=>[...gekozen].sort((a,b)=>a.t-b.t)[0],rond=x=>Math.round(x*1e4)/1e4;
function uitStappen(l){let t=0;const u=[];for(const s of l||[]){if(s.soort!="donker")u.push({...kopie(s),t:rond(t)});t+=s.seconden}return u}
function stappen(tot=0){const u=[];let nu=0;for(const b of[...S.b].sort((a,c)=>a.t-c.t)){const s=kopie(b),gat=b.t-nu;delete s.t;if(gat>.02){if(gat<.35){if(u.length)u.at(-1).seconden+=gat;else s.seconden+=gat}else u.push({soort:"donker",seconden:gat})}u.push(s);nu=eind(b)}if(tot-nu>.5)u.push({soort:"donker",seconden:tot-nu});u.forEach(s=>s.seconden=rond(s.seconden));return u}
const stand2=()=>Object.assign(kopie(S.b),{m:S.muziek?kopie(S.muziek):null});
function wijzig(f){showOud=[...showOud.slice(-79),stand2()];showVerder=[];f();bewerk=null;toonBewerk();naWijziging()}
function naWijziging(){S.b.sort((a,b)=>a.t-b.t);gekozen=new Set([...gekozen].filter(b=>S.b.includes(b)));bewaar();toonBlok();maakLengte();controleStraks()}
function bewaar(vuil=true){S.vuil=vuil&&(S.b.length>0||!!S.naam);toonNaam();clearTimeout(bewaarklok);bewaarklok=setTimeout(()=>vraag("bewaar",{stappen:stappen(),muziek:S.muziek,naam:S.naam,vuil:S.vuil}),500)}
function herstelShow(verder){const van=verder?showVerder:showOud,naar=verder?showOud:showVerder;if(!van.length)return;naar.push(stand2());const v=van.pop();S.b=[...v];gekozen=new Set;if(v.m!==undefined&&JSON.stringify(v.m)!=JSON.stringify(S.muziek)){S.muziek=v.m;strook=null;if(!v.m||nummers().every(m=>geluiden.has(m.bestand))){klaarMuziek();herstartGeluid()}else{stopGeluid();haalMuziek().then(()=>bewaar())}}naWijziging()}
/* Maakt plaats: de vaste blokken blijven zoals ze zijn, andere worden korter of schuiven opzij. */
function maakPlaats(vast){let weg=0;for(const f of[...vast].sort((a,b)=>a.t-b.t))for(const o of[...S.b]){if(vast.has(o)||eind(o)<=f.t+.001||o.t>=eind(f)-.001)continue;const staart=eind(o)-eind(f),kop=f.t-o.t;
    if(kop>=.5){if(staart>=1&&!/tekst|scroll/.test(o.soort)){const n=kopie(o);delete n.middernacht;n.t=eind(f);n.seconden=staart;S.b.push(n)}o.seconden=kop}
    else if(staart>=.5){o.t=eind(f);o.seconden=staart}else{S.b.splice(S.b.indexOf(o),1);weg++}}
  if(weg)meld(`${weg} ${weg==1?"blok is":"blokken zijn"} overschreven. Met Ctrl+Z haal je ${weg==1?"het":"ze"} terug.`)}
/* Zet nieuwe blokken neer vanaf tijdstip t, zo mogelijk in de vrije ruimte. */
function zetVanaf(l,t){const n=new Set;for(const s of l){const b={...kopie(s),t:rond(t),seconden:s.seconden||5},v=S.b.filter(o=>o.t>t+.001).reduce((m,o)=>Math.min(m,o.t),1e9);delete b.middernacht;if(v-t>=1)b.seconden=Math.min(b.seconden,v-t);S.b.push(b);n.add(b);maakPlaats(new Set([b]));t=eind(b)}gekozen=n;return t}
function voegToe(l,waar){
  if(bewerk&&S.b.includes(bewerk)){const o=bewerk,som=l.reduce((n,s)=>n+s.seconden,0);wijzig(()=>{let t=o.t;const nieuw=l.map((s,i)=>{const n=kopie(s);n.t=rond(t);n.seconden=rond(o.seconden*s.seconden/som);t+=n.seconden;if(o.karaoke)n.karaoke=true;if(!i&&o.middernacht)n.middernacht=true;return n});S.b.splice(S.b.indexOf(o),1,...nieuw);gekozen=new Set(nieuw)});meld("Opgeslagen op dezelfde plek in je show.");ga("show");return}
  const loopt=lopend(),t=waar??loopt??streep;wijzig(()=>{const e=zetVanaf(l,t);if(loopt==null)streep=e});if(tab!="show")meld(`${l.length==1?"In je show gezet":l.length+" beelden in je show gezet"} op ${klokTekst(t)}.`);else if(loopt==null)zorgZichtbaar(streep)}
setInterval(()=>{if(biebpagina!="Extra"||tab!="show"||document.hidden)return;const nu=Math.floor(Date.now()/900);document.querySelectorAll("#biebraster canvas").forEach(c=>{if(c.reeks&&c.clientWidth){c.stap=c.reeks[nu%c.reeks.length];schets(c)}})},900);
let biebpagina="Feest";function vulBieb(){const n=[...paginas(),"Extra"];$("biebpaginas").replaceChildren(...n.map(x=>{const b=document.createElement("button");b.textContent=x;b.classList.toggle("aan",x==biebpagina);b.onclick=()=>{biebpagina=x;vulBieb();b.blur()};return b}));
  const l=biebpagina=="Extra"?[]:inhoud(biebpagina);$("biebraster").replaceChildren(...l.map(s=>{const b=vak(s,()=>{if(!pas)voegToe([s]);b.blur()});b.onpointerdown=e=>e.button||sleepUit(e,s);b.oncontextmenu=e=>{e.preventDefault();menuVoor(e,s,l.indexOf(s),biebpagina)};return b}));
  if(biebpagina=="Extra")for(const x of D.extra){const b=vak(x.stappen[0],()=>{if(!pas)voegToe(x.stappen);b.blur()}),som=x.stappen.reduce((n,s)=>n+s.seconden,0);b.querySelector("span").textContent=x.naam;b.title=`${tr(x.naam)} (${x.stappen.length}x, ${rond(som)} s)`;b.querySelector("canvas").reeks=x.stappen;b.onpointerdown=e=>e.button||sleepUit(e,x.stappen[0],x.stappen);$("biebraster").append(b)}
  hertekenStraks()}
/* Slepen uit de bibliotheek naar de tijdlijn */
let pas=false;function sleepUit(e,s,l=[s]){const x=e.clientX,y=e.clientY;let g=null;const op=q=>{const r=vakel.getBoundingClientRect();return q.clientX>=r.left&&q.clientX<=r.right&&q.clientY>=r.top-10&&q.clientY<=r.bottom},plek=q=>klem(vastOp((q.clientX-vakel.getBoundingClientRect().left+vakel.scrollLeft)/zoom),0,3600);
  const beweeg=q=>{if(!g){if(Math.hypot(q.clientX-x,q.clientY-y)<6)return;g=plaat(s);g.className="geest";document.body.append(g);schets(g);document.body.style.userSelect="none"}g.style.left=q.clientX-30+"px";g.style.top=q.clientY-30+"px";sleep=op(q)?{soort:"nieuw",t:plek(q),sec:l.reduce((n,x)=>n+(x.seconden||5),0)}:null;tekenLijn();q.preventDefault()};
  const klaar=q=>{removeEventListener("pointermove",beweeg);removeEventListener("pointerup",klaar);removeEventListener("pointercancel",klaar);document.body.style.userSelect="";sleep=null;if(g){g.remove();pas=true;setTimeout(()=>pas=false,60);if(q.type=="pointerup"&&op(q)){bewerk=null;const t=plek(q),oud=streep;voegToe(l,t);streep=oud}tekenLijn()}};
  addEventListener("pointermove",beweeg);addEventListener("pointerup",klaar);addEventListener("pointercancel",klaar)}
function toonBlok(){const n=gekozen.size,s=n==1?eerste():null;$("bloknaam").textContent=s?naamVan(s):n?`${n} blokken gekozen`:"Geen blok gekozen";$("bloksec").disabled=!s;$("bloksec").value=s?+s.seconden.toFixed(2):"";$("blokbegin").disabled=!s;$("blokbegin").value=s?+s.t.toFixed(2):"";for(const b of $("blokknoppen").children)b.disabled=!(s||(n&&["blokkopie","blokweg"].includes(b.id)));$("bloknul").classList.toggle("aan",!!s?.middernacht);toonStijl();hertekenStraks()}
/* Kleur, tekst en beweging van de gekozen blokken */
const FK={wit:0,rood:16,paars:32,blauw:48,groen:64},kleurbaar=b=>["tekst","scroll","tekening","figuren"].includes(b.soort);
function kleurBlok(b,k){if(b.kleur)b.kleur=k;else if(b.punten)b.punten.forEach(p=>{if(p[2])p[2]=KNR[k]});else if(b.beelden&&k in FK)b.beelden.forEach(x=>x[3]={...x[3],color:FK[k]})}
function toonStijl(){const l=[...gekozen].filter(kleurbaar),t=l.filter(b=>b.soort=="tekst"),een=gekozen.size==1&&l[0]?.tekst?l[0]:null;$("blokstijl").hidden=!l.length;$("bloktekst").hidden=!een;if(een&&document.activeElement!=$("bloktekst"))$("bloktekst").value=een.tekst;const k=new Set(l.map(b=>b.kleur));$("blokkleur").waarde=k.size==1?l[0]?.kleur:null;$("blokkleur").toon?.();$("blokbeweging").parentElement.hidden=!t.length;if(t.length)$("blokbeweging").value=t[0].beweging}
$("bloktekst").onchange=async e=>{const b=eerste(),v=e.target.value.trim();if(!b||!v||v==b.tekst){toonStijl();return}if(b.soort=="tekst")await vraag("punten",{stappen:[{...kopie(b),tekst:v}]}).catch(x=>{toonStijl();throw x});wijzig(()=>{b.tekst=v;delete b.titel})};
$("blokbeweging").onchange=e=>wijzig(()=>gekozen.forEach(b=>{if(b.soort=="tekst")b.beweging=e.target.value}));
/* Beelden die niet op tijd te versturen zijn: rood op de tijdlijn en in een lijst. */
let tekort=new Map,controleklok,controleNr=0;
function controleStraks(){clearTimeout(controleklok);controleklok=setTimeout(controleer,600)}
async function controleer(){const nr=++controleNr,a=await vraag("controle",{stappen:stappen()});if(nr!=controleNr)return;tekort=new Map;for(const x of a.tekort){const b=S.b.find(b=>Math.abs(b.t-x.t)<.03);if(b)tekort.set(b,x)}
  const n=tekort.size;$("tekortknop").hidden=!n;$("tekortknop").textContent=n==1?"1 beeld past niet":`${n} beelden passen niet`;if($("tekortdialoog").open)toonTekort();tekenLijn()}
function gaNaar(b){gekozen=new Set([b]);zoomNaar(Math.max(zoom,45));zetStreep(b.t);vakel.scrollLeft=Math.max(0,b.t*zoom-vakel.clientWidth/2);toonBlok();tekenLijn()}
function toonTekort(){if(!tekort.size){$("tekortdialoog").close();return}$("tekortlijst").replaceChildren(...[...tekort].map(([b,x])=>{const d=document.createElement("div"),t=document.createElement("b"),n=document.createElement("span"),u=document.createElement("span"),k=document.createElement("button");d.className="rij";d.style.cssText="padding:6px 0;flex-wrap:nowrap";t.textContent=klokTekst(b.t);t.style.width="64px";n.textContent=naamVan(b);n.style.cssText="flex:1;overflow:hidden;text-overflow:ellipsis;white-space:nowrap";u.className="uitleg";const s=x.nodig.toFixed(1).replace(".",",");u.textContent=x.wie=="zelf"?`Dit blok duurt ${s} sec. te kort`:`Het blok ervoor duurt ${s} sec. te kort`;k.textContent="Ga erheen";k.onclick=()=>{$("tekortdialoog").close();gaNaar(b)};d.append(t,n,u,k);return d}))}
$("tekortknop").onclick=()=>{toonTekort();$("tekortdialoog").showModal()};
$("tekortweg").onclick=()=>{const weg=new Set(tekort.keys());wijzig(()=>{const l=[...S.b].sort((a,b)=>a.t-b.t);let vorige=null;for(const b of l){if(weg.has(b)){if(vorige&&b.t-eind(vorige)<.05)vorige.seconden=rond(eind(b)-vorige.t);if(b.middernacht){nulPunt=b.t}}else vorige=b}S.b=S.b.filter(b=>!weg.has(b));gekozen=new Set});$("tekortdialoog").close();meld(`${weg.size} beelden weggehaald. Het beeld ervoor blijft langer staan.`)};
const blokOp=t=>S.b.find(b=>b.t<=t&&t<eind(b));
function tekenVoorbeeld(){const cv=$("voorbeeld");if(!cv.clientWidth)return;const[c,b,h]=vlak(cv),t=lopend(),s=t!=null?blokOp(t):eerste()||blokOp(streep);if(s)teken(c,s,b/2,h/2,h*.94)}
$("bloksec").onchange=e=>{const v=+e.target.value,b=eerste();if(v>=.5&&v<=3600)wijzig(()=>{b.seconden=v;maakPlaats(new Set([b]))});else toonBlok()};
$("blokbegin").onchange=e=>{const v=+e.target.value,b=eerste();if(e.target.value!==""&&v>=0&&v<=3600)wijzig(()=>{b.t=v;maakPlaats(new Set([b]))});else toonBlok()};
const toonBlokLaser=()=>{stopGeluid();const s=kopie(eerste());delete s.t;vraag("toon",{stap:s})};$("bloktoon").onclick=toonBlokLaser;
function wisBlokken(){if(gekozen.size)wijzig(()=>{S.b=S.b.filter(b=>!gekozen.has(b));gekozen=new Set})}
function kopieer(){if(!gekozen.size)return false;const l=[...gekozen].sort((a,b)=>a.t-b.t),t0=l[0].t;plakbord=l.map(b=>({...kopie(b),t:b.t-t0}));plakbord.forEach(b=>delete b.middernacht);return true}
function knipUit(){if(kopieer()){const n=gekozen.size;wisBlokken();meld(`${n==1?"Blok":n+" blokken"} geknipt. Zet de streep en plak met Ctrl+V.`)}}
function plak(t=lopend()??streep){if(!plakbord.length){meld("Kopieer of knip eerst een blok.");return}wijzig(()=>{const n=new Set(plakbord.map(b=>({...kopie(b),t:rond(t+b.t)})));S.b.push(...n);gekozen=n;maakPlaats(n);if(lopend()==null)streep=Math.max(...[...n].map(eind))});zorgZichtbaar(streep)}
function dupliceer(){if(!kopieer())return;const t=Math.max(...[...gekozen].map(eind));plak(t)}
$("blokkopie").onclick=dupliceer;$("blokweg").onclick=wisBlokken;
const nulBlok=()=>wijzig(()=>{const b=eerste(),w=b.middernacht;S.b.forEach(s=>delete s.middernacht);if(!w)b.middernacht=true});$("bloknul").onclick=nulBlok;
function splits(t=streep){const a=S.b.find(b=>b.t+.5<=t&&t<=eind(b)-.5);if(!a){meld("Zet de streep eerst midden in een blok.",true);return}wijzig(()=>{const b=kopie(a);delete b.middernacht;b.t=rond(t);b.seconden=eind(a)-t;a.seconden=t-a.t;S.b.push(b);gekozen=new Set([b])})}
$("blokknip").onclick=()=>splits();
function bewerkBlok(){const s=eerste();if(!s)return;if(s.soort=="tekst"||s.soort=="scroll"){$("bericht").value=s.tekst;kaarten={};$("tekstkleur").waarde=s.kleur;$("tekstkleur").toon();if(s.hoogte){$("hoogte").value=s.hoogte;$("tekstbeweging").value=s.beweging}tekstAnders();ga("tekst")}
  else if(s.punten){onthoud();vw=[naarLijnen(kopie(s.punten))];kies=-1;ga("tekenen")}else{meld("Dit is een vast figuur van de laser. Sleep een ander figuur op deze plek.");return}bewerk=s;toonBewerk()}
/* Een regel blijft een blok; alleen meer regels of te lange tekst worden meer beelden binnen dezelfde tijd. */
async function slaBewerktOp(){const o=bewerk;if(!o||!S.b.includes(o)){toonBewerk();return}
  if(o.punten)return voegToe([await tekening()]);
  const v=$("bericht").value.trim(),kleur=$("tekstkleur").waarde;if(!v){meld("Typ eerst een tekst.");return}
  if(o.soort=="scroll"||kleur=="regenboog"){const l=(await tekstvraag(true)).stappen;if(l?.length)voegToe(l);return}
  if(!v.includes("\n")){const eigen=tekstbeelden.length==1?kaarten[kaartSleutel(tekstbeelden,0)]||{}:{},n={...kopie(o),tekst:v,kleur,hoogte:+$("hoogte").value,beweging:$("tekstbeweging").value,...(eigen.kleur&&{kleur:eigen.kleur}),...(eigen.beweging&&{beweging:eigen.beweging})};delete n.titel;
    if(v.length<=Math.max(24,o.tekst.length)){let past=true;try{await vraag("punten",{stappen:[n]})}catch{past=false}if(past)return voegToe([n])}}
  voegToe((await tekstvraag(false)).stappen)}
function toonBewerk(){const o=bewerk&&S.b.includes(bewerk)?bewerk:null;document.querySelectorAll(".bewerkbalk").forEach(d=>{d.hidden=!o||(d.parentElement.id=="tekst")!=["tekst","scroll"].includes(o.soort);if(o)d.firstChild.textContent=`Je bewerkt het blok op ${Math.floor(o.t/60)}:${(o.t%60).toFixed(1).padStart(4,"0")}`})}
document.querySelectorAll(".bewerkbalk").forEach(d=>{const[op,weg]=d.querySelectorAll("button");op.onclick=slaBewerktOp;weg.onclick=()=>{bewerk=null;toonBewerk();ga("show")}});
$("blokbewerk").onclick=bewerkBlok;
/* Vult lege stukken met bewegende feestfiguren, op de maat */
function vulLeeg(min=4,m=audio?nummers()[0]:null,tot=audio?audio.duration-1:duur()){const tel=m?60/m.bpm:.5,F=D.paginas.Feest.filter(s=>s.soort=="figuren");let nu=m?(m.t?m.t:Math.min(m.eerste,2)):0,n=0,vorig=null;const nieuw=[];
  for(const b of[...S.b].sort((a,b)=>a.t-b.t).concat({t:tot,seconden:0})){if(b.t>tot)break;let g=b.t-nu;while(g>=min){let s;do s=F[Math.floor(Math.random()*F.length)];while(s===vorig);vorig=s;let d=16*tel;while(d<6)d*=2;if(g-d<min)d=g;nieuw.push({...kopie(s),t:rond(nu),seconden:rond(d),vulling:true});nu+=d;g-=d;n++}nu=Math.max(nu,eind(b))}S.b.push(...nieuw);return n}

const SOORT={tekst:["#4b3a08","#ffcc4d"],scroll:["#4b3a08","#ffcc4d"],tekening:["#0d3a44","#35cfe6"],reeks:["#3d1747","#d56bf0"],figuur:["#172c56","#6c9dff"],figuren:["#172c56","#6c9dff"],effect:["#123d24","#37d67a"],donker:["#1b1f26","#77859a"]};
/* ---- show: tijdlijn ---- */
const RH=30,DH=24,GY=RH+DH,BH=86;let GH=88,BY=GY+GH+8;const vakel=$("lijnvak"),cvl=$("lijn");let sleep=null;
const totaal=()=>Math.max(duur()+5,streep+5,audio?audio.duration:0,20);
function maakHoogte(){const h=nummers().length>1?136:88;if(h==GH)return;GH=h;BY=GY+GH+8;vakel.style.height=188+GH+"px"}
function maakLengte(){maakHoogte();const b=Math.max(totaal()*zoom,vakel.clientWidth);$("lengte").style.width=b+"px";tekenLijn()}
function klokTekst(t,d=1){t=Math.round(t*10**d)/10**d;const m=Math.floor(t/60),s=t-m*60;return m+":"+s.toFixed(d).padStart(d?3+d:2,"0")}
function tekenLijn(){if(!vakel.clientWidth)return;const b=vakel.clientWidth,h=vakel.clientHeight;cvl.style.width=b+"px";cvl.style.height=h+"px";const[c]=vlak(cvl,b,h),x0=vakel.scrollLeft,X=t=>t*zoom-x0,t0=x0/zoom,t1=(x0+b)/zoom;
  c.fillStyle="#141920";c.fillRect(0,0,b,RH);
  const trap=[.1,.5,1,5,10,30,60,300],groot=[1,5,10,15,30,60,120,300].find(s=>s*zoom>=70)||600,klein=trap.find(s=>s*zoom>=8)||600;
  for(let i=Math.floor(t0/klein);i*klein<=t1;i++){const t=i*klein,x=Math.round(X(t))+.5,sec=Math.abs(t-Math.round(t))<.001;c.strokeStyle=sec?"#56637a":"#333d4c";c.beginPath();c.moveTo(x,RH-(sec?10:5));c.lineTo(x,RH);c.stroke()}
  c.font="13px Segoe UI";c.textAlign="left";c.textBaseline="middle";
  for(let i=Math.floor(t0/groot);i*groot<=t1;i++){const t=i*groot,x=Math.round(X(t))+.5,min=t%60==0;c.strokeStyle=min?"#7d8da6":"#2c3542";c.lineWidth=min?2:1;c.beginPath();c.moveTo(x,0);c.lineTo(x,h);c.stroke();c.lineWidth=1;c.fillStyle=min?"#fff":"#b4c0d0";c.fillText(klokTekst(t,0),x+5,11)}
  if(audio&&S.muziek)tekenStroken(c,b,X,x0,t0,t1);
  else{c.fillStyle="#66748a";c.textAlign="center";c.fillText("Kies muziek om hier de golfvorm te zien",b/2,GY+GH/2)}
  c.fillStyle="#15191f";c.fillRect(0,RH,b,DH-2);const dl=S.muziek?.delen||[];dl.forEach((d,i)=>{const a=X(d.t),z=X(dl[i+1]?dl[i+1].t:totaal());if(z<0||a>b)return;c.fillStyle="#3a3112";c.fillRect(a+1,RH+1,z-a-2,DH-4);c.fillStyle=KLEUR.geel;c.fillRect(a,RH,2,DH-2);c.save();c.beginPath();c.rect(a,RH,z-a,DH);c.clip();c.textAlign="left";c.textBaseline="middle";c.font="13px Segoe UI";c.fillText(d.naam,Math.max(a,0)+8,RH+DH/2-1);c.restore()});if(audio&&!dl.length){c.fillStyle="#7f8da0";c.textAlign="left";c.font="12px Segoe UI";c.textBaseline="middle";c.fillText("Dubbelklik hier om een songdeel te benoemen",8,RH+DH/2-1)}
  c.fillStyle="#0d1116";c.fillRect(0,BY,b,BH);
  for(const s of S.b){const a=X(s.t),z=X(eind(s));if(z<0||a>b)continue;const w=z-a,k=gekozen.has(s);c.save();c.beginPath();c.rect(a,BY-3,w,BH+6);c.clip();const sk=SOORT[s.soort];c.fillStyle=k?"#5a6b85":sk[0];c.fillRect(a+1,BY,w-2,BH);c.fillStyle="#000b";c.fillRect(a+3,BY+3,Math.max(0,w-6),BH-26);c.strokeStyle=k?"#fff":sk[1];c.lineWidth=k?2.5:1;c.strokeRect(a+1,BY+1,w-2,BH-2);
    if(w>24){const m=Math.min(56,w-6);teken(c,s,a+m/2+3,BY+32,m)}if(w>46){c.fillStyle="#d5dde8";c.font="12px Segoe UI";c.textAlign="left";c.textBaseline="middle";c.fillText(naamVan(s),a+6,BY+BH-13)}if(w>110){c.fillStyle="#91a0b4";c.textAlign="right";c.fillText(s.seconden.toFixed(1)+"s",z-7,BY+13)}c.restore();if(tekort.has(s)){c.fillStyle="#ff4b4b44";c.fillRect(a+1,BY,Math.max(w-2,3),BH);c.fillStyle=KLEUR.rood;c.fillRect(a,BY-6,Math.max(w,5),5);c.fillRect(a,BY+BH+1,Math.max(w,5),4)}
    if(s.middernacht){c.fillStyle=KLEUR.geel;c.fillRect(a-1,RH,3,h-RH);c.font="bold 13px Segoe UI";c.textAlign="left";c.textBaseline="middle";c.fillStyle="#000c";c.fillRect(a+2,GY+2,38,20);c.fillStyle=KLEUR.geel;c.fillText("0:00",a+6,GY+12)}}
  if(!S.b.length){c.fillStyle="#66748a";c.textAlign="center";c.font="14px Segoe UI";c.fillText("Zet de streep op een tijd en klik hieronder beelden aan, of sleep ze hierheen",b/2,BY+BH/2)}
  if(sleep?.soort=="nieuw"){c.fillStyle="#5aa2ff55";c.fillRect(X(sleep.t),BY,sleep.sec*zoom,BH);c.fillStyle=KLEUR.blauw;c.fillRect(X(sleep.t)-1,BY-6,3,BH+12);c.font="bold 13px Segoe UI";c.textAlign="left";c.textBaseline="middle";c.fillText(klokTekst(sleep.t),X(sleep.t)+6,BY+12)}
  if(sleep?.soort=="vak"&&sleep.bewogen){const a=X(Math.min(sleep.t0,sleep.t)),z=X(Math.max(sleep.t0,sleep.t));c.fillStyle="#5aa2ff33";c.fillRect(a,BY-4,z-a,BH+8);c.strokeStyle=KLEUR.blauw;c.strokeRect(a,BY-4,z-a,BH+8)}
  if(sleep?.soort=="tijd"&&lopend()!=null){c.fillStyle="#fff";c.fillRect(X(streep)-1,0,2,h)}
  const t=lopend(),p=X(t??streep);c.fillStyle=t!=null?KLEUR.rood:"#fff";c.fillRect(p-1,0,2,h);c.beginPath();c.moveTo(p-7,0);c.lineTo(p+7,0);c.lineTo(p,11);c.fill();$("tijd").textContent=klokTekst(t??streep)}
vakel.onscroll=tekenLijn;
function zoomNaar(z,px){z=klem(z,Math.max(.5,vakel.clientWidth/totaal()/1.05),400);px=px??vakel.clientWidth/2;const t=(vakel.scrollLeft+px)/zoom;zoom=z;maakLengte();vakel.scrollLeft=t*zoom-px;tekenLijn()}
vakel.addEventListener("wheel",e=>{e.preventDefault();if(e.shiftKey||Math.abs(e.deltaX)>Math.abs(e.deltaY))vakel.scrollLeft+=e.deltaX||e.deltaY;else zoomNaar(zoom*Math.exp(-e.deltaY*.0016),e.clientX-vakel.getBoundingClientRect().left)},{passive:false});
$("zoomin").onclick=()=>zoomNaar(zoom*1.5,streep*zoom-vakel.scrollLeft>0&&streep*zoom-vakel.scrollLeft<vakel.clientWidth?streep*zoom-vakel.scrollLeft:undefined);$("zoomuit").onclick=()=>zoomNaar(zoom/1.5);$("zoompas").onclick=()=>{zoomNaar(0);vakel.scrollLeft=0};
function zorgZichtbaar(t){const x=t*zoom;if(x<vakel.scrollLeft||x>vakel.scrollLeft+vakel.clientWidth-60)vakel.scrollLeft=x-80}
function opLijn(e){const q=vakel.getBoundingClientRect(),x=e.clientX-q.left+vakel.scrollLeft,y=e.clientY-q.top,t=x/zoom;if(y<BY-4)return opStrook(x,y,t)||{soort:"tijd",t};
  let best=null,af=7;for(const b of S.b)for(const kant of["r","l"]){const p=(kant=="r"?eind(b):b.t)*zoom,d=Math.abs(p-x),binnen=kant=="r"?x<=p:x>=p,m=Math.min(7,b.seconden*zoom/4);if(d<=(binnen?m:4)&&d<af){af=d;best={soort:"rand",b,kant,t}}}if(best)return best;const b=blokOp(t);return b?{soort:"blok",b,t}:{soort:"leeg",t}}
cvl.onpointerdown=e=>{if(e.button)return;vakel.focus({preventScroll:true});const p=opLijn(e);cvl.setPointerCapture(e.pointerId);if(p.soort=="tijd"){strook=null;zetStreep(p.t);sleep={soort:"tijd"};return}if(p.soort=="strook"){pakStrook(p,e);return}strook=null;
  if(p.soort=="leeg"){if(!e.ctrlKey&&!e.shiftKey)gekozen=new Set;zetStreep(p.t);sleep={soort:"vak",t0:p.t,t:p.t,x:e.clientX,basis:new Set(gekozen)};toonBlok();return}
  if(e.ctrlKey||e.shiftKey){if(e.shiftKey&&gekozen.size){const l=[...gekozen,p.b],a=Math.min(...l.map(b=>b.t)),z=Math.max(...l.map(eind));gekozen=new Set(S.b.filter(b=>b.t>=a-.001&&eind(b)<=z+.001))}else gekozen.has(p.b)?gekozen.delete(p.b):gekozen.add(p.b);toonBlok();return}
  if(!gekozen.has(p.b))gekozen=new Set([p.b]);const o=p.soort=="rand"&&S.b.find(b=>b!==p.b&&Math.abs(p.kant=="r"?b.t-eind(p.b):eind(b)-p.b.t)<.03);
  sleep={...p,buur:o||null,x:e.clientX,bewogen:false,oud:stand2(),van:new Map([...gekozen].map(b=>[b,b.t])),a:p.b.t,z:eind(p.b),ba:o?o.t:0,bz:o?eind(o):0};toonBlok()};
cvl.onpointermove=e=>{const p=opLijn(e);if(!sleep){cvl.style.cursor=p.deel?{links:"ew-resize",rechts:"ew-resize",in:"col-resize",uit:"col-resize",db:"ns-resize"}[p.deel]||"grab":{rand:"ew-resize",blok:"grab",tijd:"pointer"}[p.soort]||"default";return}if(sleep.soort=="nieuw")return;
  if(sleep.soort=="tijd"){zetStreep(p.t);return}if(!sleep.bewogen&&Math.abs(e.clientX-sleep.x)<4&&!(sleep.soort=="strook"&&Math.abs(e.clientY-sleep.y)>=4))return;sleep.bewogen=true;
  const r=vakel.getBoundingClientRect();if(e.clientX>r.right-30)vakel.scrollLeft+=14;else if(e.clientX<r.left+30)vakel.scrollLeft-=14;
  if(sleep.soort=="vak"){sleep.t=p.t;const a=Math.min(sleep.t0,p.t),z=Math.max(sleep.t0,p.t);gekozen=new Set([...sleep.basis,...S.b.filter(b=>eind(b)>a&&b.t<z)]);toonBlok();return}
  if(sleep.soort=="strook"){sleepStrook(p,e);return}const b=sleep.b,o=sleep.buur;
  if(sleep.soort=="rand"){let t=vastBijna(p.t,new Set([b,o]));if(sleep.kant=="r"){const max=o?sleep.bz-.5:S.b.filter(x=>x!==b&&x.t>=sleep.z-.01).reduce((m,x)=>Math.min(m,x.t),3600);t=klem(t,b.t+.5,max);b.seconden=t-b.t;if(o){o.t=t;o.seconden=sleep.bz-t}}else{const min=o?sleep.ba+.5:S.b.filter(x=>x!==b&&eind(x)<=sleep.a+.01).reduce((m,x)=>Math.max(m,eind(x)),0);t=klem(t,min,sleep.z-.5);b.t=t;b.seconden=sleep.z-t;if(o)o.seconden=t-o.t}$("bloksec").value=b.seconden.toFixed(2);$("blokbegin").value=b.t.toFixed(2)}
  else{const d0=p.t-sleep.t,doel=vastBijna(sleep.a+d0,gekozen,b.seconden);const d=Math.max(doel-sleep.a,-Math.min(...sleep.van.values()));for(const[x,t]of sleep.van)x.t=t+d;$("blokbegin").value=b.t.toFixed(2)}maakLengte()};
cvl.onpointerup=()=>{const s=sleep;sleep=null;if(s?.soort=="strook"){legStrook(s);return}if(s?.soort=="tijd"&&lopend()!=null){if(luisterStart!=null)$("luister").click();else speel()}if(s&&["rand","blok"].includes(s.soort)){if(s.bewogen){showOud=[...showOud.slice(-79),s.oud];showVerder=[];bewerk=null;S.b.forEach(b=>{b.t=rond(b.t);b.seconden=rond(b.seconden)});if(s.soort=="blok")maakPlaats(gekozen);naWijziging();return}if(gekozen.size>1){gekozen=new Set([s.b]);toonBlok()}}tekenLijn()};
cvl.onpointercancel=()=>{if(sleep?.oud){if(sleep.soort=="strook"){S.muziek=sleep.oud.m;strook=null;klaarMuziek()}S.b=[...sleep.oud];gekozen=new Set}sleep=null;naWijziging()};
/* Klikt vast op de maat, op andere blokken en op de streep */
function vastBijna(t,behalve,lengte=0){const pt=8/zoom,punten=[streep];for(const b of S.b)if(!behalve.has(b))punten.push(b.t,eind(b));let best=null,af=pt;for(const p of punten)for(const o of lengte?[0,lengte]:[0]){const d=Math.abs(p-o-t);if(d<af){af=d;best=p-o}}return Math.max(0,best??vastOp(t))}
/* Rechtermuisknop */
function toonMenu(e,l,kleur){const m=$("menu");m.replaceChildren(...l.filter(Boolean).map(([t,f,uit])=>{const b=document.createElement("button");b.textContent=t;b.disabled=!!uit;b.onclick=()=>{m.style.display="none";f()};return b}));if(kleur){const d=document.createElement("div");d.className="kleuren";d.style.padding="8px";kleurknoppen(d,D.kleuren,null,k=>{m.style.display="none";wijzig(()=>gekozen.forEach(b=>kleurBlok(b,k)))});m.prepend(d)}m.style.display="flex";m.style.left=Math.min(e.clientX,innerWidth-m.offsetWidth-8)+"px";m.style.top=Math.min(e.clientY,innerHeight-m.offsetHeight-8)+"px"}
cvl.oncontextmenu=e=>{e.preventDefault();const p=opLijn(e),b=p.b,leeg=!plakbord.length;if(p.soort=="strook"){strookMenu(e,p);return}if(b){if(!gekozen.has(b))gekozen=new Set([b]);toonBlok();const n=gekozen.size,een=n==1;toonMenu(e,[["Knippen (Ctrl+X)",knipUit],["Kopieren (Ctrl+C)",kopieer],["Hier plakken",()=>plak(vastOp(p.t)),leeg],["Dupliceren (Ctrl+D)",dupliceer],[een?"Wissen (Delete)":`${n} blokken wissen (Delete)`,wisBlokken],een&&["In tweeen knippen",()=>splits(p.t)],een&&["Bewerken",bewerkBlok],een&&["Toon op laser",toonBlokLaser],een&&["Rek uit tot volgende blok",()=>{const v=S.b.filter(o=>o.t>=eind(b)-.01&&o!==b).reduce((m,o)=>Math.min(m,o.t),audio?audio.duration:eind(b));if(v>eind(b))wijzig(()=>b.seconden=v-b.t)}],een&&[b.middernacht?"Begint niet meer om 0:00":"Begint om 0:00",nulBlok]],[...gekozen].some(kleurbaar))}
  else toonMenu(e,[["Streep hier zetten",()=>zetStreep(p.t)],["Hier spelen",()=>{zetStreep(p.t);speel()}],["Hier plakken (Ctrl+V bij streep)",()=>plak(vastOp(p.t)),leeg],["Alles kiezen (Ctrl+A)",()=>{gekozen=new Set(S.b);toonBlok()}],["Alles vanaf hier kiezen",()=>{gekozen=new Set(S.b.filter(b=>b.t>=p.t));toonBlok()}],["Lege stukken vullen met feestfiguren",()=>{let n;wijzig(()=>n=vulLeeg());meld(n?`${n} figuren toegevoegd.`:"Er zijn geen lege stukken van 4 seconden of langer.")}]])};
cvl.ondblclick=e=>{const y=e.clientY-cvl.getBoundingClientRect().top,p=opLijn(e);if(y>=BY-4){if(p.b)bewerkBlok();return}if(p.soort=="strook"){if(p.deel=="db")wijzigMuziek(()=>p.m.db=0);else{toonMuziek();$("muziekdialoog").showModal()}return}if(!S.muziek||y<RH||y>GY)return;
  const l=S.muziek.delen=S.muziek.delen||[],bij=l.find((d,i)=>d.t<=p.t&&(!l[i+1]||p.t<l[i+1].t)&&p.t-d.t<90/zoom),n=prompt(bij?"Nieuwe naam (leeg maken haalt het weg):":"Naam van dit songdeel, zoals Intro of Refrein:",bij?bij.naam:"");if(n===null)return;
  wijzig(()=>{if(bij){if(n.trim())bij.naam=n.trim().slice(0,30);else l.splice(l.indexOf(bij),1)}else if(n.trim()){l.push({t:vastOp(p.t),naam:n.trim().slice(0,30)});l.sort((a,b)=>a.t-b.t)}})};
function zoekDelen(a,m=a){ // rustige, gewone en harde stukken van minstens 8 maten
  const maat=240/m.bpm,g=[],st=a.sterkte;for(let t=m.eerste%maat;t+maat<=a.buf.duration;t+=4*maat){const d=st.slice(Math.floor(t*10),Math.floor((t+4*maat)*10));g.push([t,d.reduce((a,b)=>a+b,0)/(d.length||1)])}
  const o=g.map(x=>x[1]).sort((a,b)=>a-b),laag=o[Math.floor(o.length/3)],hoog=o[Math.floor(o.length*2/3)],uit=[];for(const[t,v]of g){const n=hoog<laag*1.25?"Nummer":v<=laag?"Rustig":v>=hoog?"Hard":"Midden";if(!uit.length||(uit.at(-1).naam!=n&&t-uit.at(-1).t>=8*maat-.1))uit.push({t:uit.length?+t.toFixed(2):0,naam:n})}return uit}
function vastOp(t){if(!$("vast").checked||!audio)return Math.round(t*10)/10;const m=lied(t),b=60/m.bpm;return Math.max(0,m.eerste+Math.round((t-m.eerste)/b)*b)}
function zetStreep(t){streep=klem(t,0,Math.max(totaal()-5,audio?audio.duration:0));tekenLijn();tekenVoorbeeld();toonMaat()}

/* ---- songtekst met tijden ---- */
const tijdNaar=(u,m,s)=>(+u||0)*3600+ +m*60+ +String(s).replace(",",".").replace(":",".");
function leesTijden(txt){const l=[];txt=txt.replace(/\r/g,"").replace(/^\uFEFF/,"");
  if(txt.includes("-->")){for(const blok of txt.split(/\n\s*\n/)){const m=blok.match(/(?:(\d+):)?(\d+):(\d+[.,]\d+)\s*-->\s*(?:(\d+):)?(\d+):(\d+[.,]\d+)[^\n]*\n([\s\S]*)/);if(m)l.push({t:tijdNaar(m[1],m[2],m[3]),einde:tijdNaar(m[4],m[5],m[6]),tekst:m[7].replace(/<[^>]*>|\{[^}]*\}/g,"").replace(/\s+/g," ").trim()})}return l.sort((a,b)=>a.t-b.t)}
  const o=txt.match(/\[offset:\s*([+-]?\d+)\s*\]/i),af=o?+o[1]/1000:0;
  for(const r of txt.split("\n")){const m=[...r.matchAll(/\[(\d+):(\d+(?:[.:,]\d+)?)\]/g)];if(!m.length)continue;let rest=r.slice(m.at(-1).index+m.at(-1)[0].length),w=null;const wt=[...rest.matchAll(/<(\d+):(\d+(?:[.:,]\d+)?)>([^<]*)/g)];if(wt.length)w=wt.map(x=>[tijdNaar(0,x[1],x[2]),x[3].trim()]).filter(x=>x[1]);const tekst=rest.replace(/<[^>]*>/g," ").replace(/\s+/g," ").trim();
    m.forEach((x,i)=>{const t=tijdNaar(0,x[1],x[2]),d=t-tijdNaar(0,m[0][1],m[0][2]);l.push({t:Math.max(0,t-af),tekst,woorden:w&&w.map(q=>[q[0]+d-af,q[1]])})})}
  l.sort((a,b)=>a.t-b.t);l.forEach((x,i)=>x.einde=l[i+1]?l[i+1].t:x.t+5);return l.filter(x=>x.tekst)}
const kaal=()=>$("songtekst").value.split("\n").map(r=>r.replace(/\[[^\]]*\]|<[^>]*>/g,"").trim()).filter(Boolean);
function songStand(){const l=leesTijden($("songtekst").value),n=kaal().length;$("songzet").disabled=!l.length;$("songtik").disabled=!audio||!n;$("songlrc").disabled=!l.length;$("songstand").textContent=(audio&&nummers().length>1?`Voor nummer ${nummers().indexOf(songLied())+1}: ${titel(songLied())}. Een ander nummer? Zet eerst de streep daarin. `:"")+(l.length?`${l.length} regels met tijden gevonden, van ${klokTekst(l[0].t)} tot ${klokTekst(l.at(-1).t)}.`:n?audio?`${n} regels zonder tijden. Klik op Meetikken en geef op de muziek aan wanneer elke regel begint.`:`${n} regels zonder tijden. Kies eerst muziek, dan kun je ze meetikken.`:"Open een timingbestand (.lrc, .srt of .vtt), of plak hier de tekst van je nummer.")}
$("songtekst").oninput=()=>{songStand();toonEerst()};
/* Alles verschuiven zodat de eerste regel op een gekozen moment valt (tijd op de tijdlijn). */
const eersteRegel=()=>leesTijden($("songtekst").value)[0]?.t;
function toonEerst(){const t=eersteRegel(),geen=t==null;for(const i of["songeerst","songstreep","songluister"])$(i).disabled=geen||(i=="songluister"&&!audio);if(document.activeElement!=$("songeerst"))$("songeerst").value=geen?"":klokTekst(Math.max(0,songT+t-(+$("songvroeg").value||0)));$("songstreep").textContent=`Bij de streep (${klokTekst(streep)})`}
function zetEerst(t){const e=eersteRegel();if(e==null||t==null)return;$("songvroeg").value=+(e-(t-songT)).toFixed(2);document.activeElement?.blur();toonEerst()}
$("songvroeg").oninput=toonEerst;$("songeerst").onchange=e=>{const t=leesTijd(e.target.value);t==null?toonEerst():zetEerst(t)};$("songstreep").onclick=()=>zetEerst(streep);
let luistert=false;const luisterKlaar=()=>{if(luistert){luistert=false;stopGeluid();$("songluister").textContent="Luister en klik bij de eerste regel";$("songluister").classList.remove("hoofd")}};
$("songluister").onclick=()=>{if(luistert){const t=lopend();luisterKlaar();if(t!=null)zetEerst(Math.max(songT,t-.3));return}if(stand.loopt)vraag("uit");stopGeluid();tikVanaf(Math.max(0,songT));luistert=true;$("songluister").textContent="Nu begint de eerste regel (spatie)";$("songluister").classList.add("hoofd");$("songluister").focus()};
$("songdialoog").addEventListener("close",luisterKlaar);/* Tijden in een songtekst tellen vanaf het begin van het eigen nummer. */
let songT=0,songVoor=null;const songLied=()=>nummers().find(m=>basis(m)==songT)||nummers()[0];
$("songknop").onclick=()=>{songT=audio?basis(lied(streep)):0;const m=audio?songLied():null,k=m?m.naam+"@"+basis(m):"";if(k!=songVoor){$("songtekst").value=m?.tekst||(m&&nummers().length==1?S.muziek.tekst:"")||(songVoor==null||songVoor==""?$("songtekst").value:"");songVoor=k}if(m)$("songvroeg").value=m.vroeg??.3;songStand();toonEerst();$("songdialoog").showModal()};
$("songopen").onclick=()=>kiesBestand(".lrc,.srt,.vtt,.txt",async f=>{$("songtekst").value=await leesTekst(f);songStand();toonEerst()});
async function leesTekst(f){const b=await f.arrayBuffer();try{return new TextDecoder("utf-8",{fatal:true}).decode(b)}catch{return new TextDecoder("windows-1252").decode(b)}}
async function zetSongtekst(){const m=audio?songLied():null,af=m?basis(m):0,kop=m?m.t:0,slot=m?eindeLied(m):1e9,v=+$("songvroeg").value||0,l=leesTijden($("songtekst").value).filter(x=>x.t-v<slot-af&&x.t-v>kop-af-.8);if(!l.length){meld("Met deze verschuiving valt alle tekst buiten het nummer.",true);return}if(m)m.vroeg=v;stopGeluid();const a=await vraag("karaoke",{regels:l,kleur:$("songkleur").waarde,hoofdletters:$("songhoofd").checked,kleuren:$("songwissel").checked});
  let gevuld=0;wijzig(()=>{S.b=S.b.filter(b=>b.t<kop-.6||b.t>=slot-.6||!b.karaoke&&!($("songvul").checked&&b.vulling));const n=new Set(a.blokken.map(b=>({...b,t:rond(Math.max(0,b.t-v+af)),karaoke:true})));S.b.push(...n);gekozen=new Set;maakPlaats(n);if($("songvul").checked)gevuld=m?vulLeeg(5,m,slot-1):vulLeeg(5)});if(m)m.tekst=$("songtekst").value;bewaar();if($("songdialoog").open)$("songdialoog").close();ga("show");streep=kop;$("zoompas").click();
  meld(`${l.length} regels op de tijdlijn gezet, verdeeld over ${a.blokken.length} beelden.${gevuld?` ${gevuld} figuren vullen de stiltes.`:""}${a.verschoven>.25?`\nBij snelle stukken staat tekst tot ${String(a.verschoven).replace(".",",")} seconde eerder of later in beeld.`:""}`)}
$("songzet").onclick=zetSongtekst;$("songdicht").onclick=()=>$("songdialoog").close();
$("songlrc").onclick=()=>{const a=document.createElement("a");a.href=URL.createObjectURL(new Blob([$("songtekst").value],{type:"text/plain"}));a.download=(audio?songLied().naam:"songtekst").replace(/\.\w+$/,"")+".lrc";a.click()};
/* Meetikken */
let tikregels=null,tiktijd=[];const lrcTijd=t=>`[${String(Math.floor(t/60)).padStart(2,"0")}:${(t%60).toFixed(2).padStart(5,"0")}]`;
function tikStand(){const n=tiktijd.length;$("tiknu").textContent=n?tikregels[n-1]:"(wacht op de eerste regel)";$("tikstraks").textContent=n<tikregels.length?"Straks: "+tikregels[n]:"Dit was de laatste regel.";$("tiktel").textContent=`${n} van ${tikregels.length}`}
function tikVanaf(t){const e=Date.now()/1000+.3+Math.max(0,vertraging());startGeluid(e,t);luisterStart=e-t}
$("songtik").onclick=()=>{if(stand.loopt)vraag("uit");tikregels=kaal();tiktijd=[];$("songinvoer").hidden=true;$("tikvak").hidden=false;tikStand();stopGeluid();tikVanaf(Math.max(0,songT))};
function tikKlaar(bewaren){stopGeluid();$("songinvoer").hidden=false;$("tikvak").hidden=true;if(bewaren&&tiktijd.length)$("songtekst").value=tiktijd.map((t,i)=>lrcTijd(Math.max(0,t-songT))+tikregels[i]).join("\n")+(tiktijd.length<tikregels.length?"\n"+tikregels.slice(tiktijd.length).join("\n"):"");tikregels=null;songStand()}
function tikRegel(){const t=lopend();if(t==null||tiktijd.length>=tikregels.length)return;tiktijd.push(t);tikStand()}
function tikTerug(){if(!tiktijd.length)return;const t=tiktijd.pop();tikStand();tikVanaf(Math.max(songT,t-4))}
$("tikhier").onclick=tikRegel;$("tikterug").onclick=tikTerug;$("tikklaar").onclick=()=>tikKlaar(true);$("tikstop").onclick=()=>tikKlaar(false);
$("songdialoog").onclose=()=>{if(tikregels)tikKlaar(true)};
/* Bestanden kiezen of op het venster laten vallen */
const TEKSTBESTAND=/\.(lrc|srt|vtt)$/i;
async function openBestanden(l,vervang,plek){const pak=l.find(f=>/\.(lasershow|zip)$/i.test(f.name));if(pak){importeer(pak);return}const liedjes=l.filter(f=>/^audio\//.test(f.type)||/\.(mp3|m4a|wav|flac|ogg|aac|opus)$/i.test(f.name)),teksten=l.filter(f=>TEKSTBESTAND.test(f.name));
  if(!liedjes.length&&!teksten.length){meld("Laat hier muziek of een .lrc, .srt of .vtt bestand vallen.");return}
  if(liedjes.length){const nieuw=await voegMuziek(liedjes,vervang,plek);if(!nieuw)return;songT=nieuw[0].t}else songT=audio?basis(lied(streep)):0;
  const kaalNaam=s=>s.replace(/\.\w+$/,"").toLowerCase();
  for(const[i,f]of teksten.entries()){const m=audio?nummers().filter(m=>kaalNaam(m.naam)==kaalNaam(f.name)).at(-1)||(teksten.length==1?songLied():nummers()[Math.max(0,nummers().indexOf(songLied()))+(i?1:0)]):null;if(m)songT=basis(m);$("songtekst").value=await leesTekst(f);songVoor=m?m.naam+"@"+basis(m):"";if(leesTijden($("songtekst").value).length)await zetSongtekst();else{songStand();$("songdialoog").showModal();return}}}
addEventListener("dragover",e=>{if([...e.dataTransfer.types].includes("Files"))e.preventDefault()});addEventListener("drop",e=>{if(e.dataTransfer.files.length){e.preventDefault();const l=[...e.dataTransfer.files],p=tab=="show"&&S.muziek&&e.target==cvl?opLijn(e):null;ga("show");openBestanden(l,false,p&&["strook","tijd"].includes(p.soort)?vastOp(p.t):undefined)}});

/* ---- muziek ---- */
let ctx,bus,begrenzer,audio=null,bron=null,strook=null,luisterStart=null,geplandVoor=null,muziekStraks=false;
let regelaar;const volume=()=>(+$("volume").value/100)**2;
function zetVolume(){$("volumetekst").textContent=$("volume").value+"%";if(regelaar)regelaar.gain.setTargetAtTime(volume(),ctx.currentTime,.03);try{localStorage.volume=$("volume").value}catch{}}
try{$("volume").value=localStorage.volume??100}catch{}$("volumetekst").textContent=$("volume").value+"%";$("volume").oninput=zetVolume;
const maakCtx=()=>{if(!ctx){ctx=new AudioContext({latencyHint:"playback"});regelaar=ctx.createGain();regelaar.gain.value=volume();regelaar.connect(ctx.destination);bus=ctx.createGain();bus.connect(regelaar);begrenzer=ctx.createDynamicsCompressor();const na=ctx.createGain();for(const[k,v]of Object.entries({threshold:-2,knee:0,ratio:20,attack:.002,release:.15}))begrenzer[k].value=v;na.gain.value=.88;begrenzer.connect(na).connect(bus)}if(ctx.state=="suspended")ctx.resume();return ctx};
const vertraging=()=>klem(+$("vertraging").value||0,-1,3);
/* Elk nummer is een losse strook met een eigen bestand. t: begin op de tijdlijn, duur: hoe lang je hem hoort, van: waar het nummer in het bestand begint, knip: wat er van het begin af is, heel: hoe lang het hele nummer is, in/uit: fades in seconden, db: volume, spoor: 0 of 1. */
const geluiden=new Map,klaarOp=m=>m.t+(m.duur||0),basis=m=>rond(m.t-(m.knip||0)),sterk=db=>10**((db||0)/20);
const bocht=x=>{x=klem(x,0,1);return Math.sin(Math.PI/2*x*x*(3-2*x))},fade=(m,u)=>(m.in>0&&u<m.in?bocht(u/m.in):1)*(m.uit>0&&u>m.duur-m.uit?bocht((m.duur-u)/m.uit):1);
const overlapt=(a,b)=>a!==b&&a.t<klaarOp(b)-.05&&b.t<klaarOp(a)-.05,geluidVan=m=>geluiden.get(m.bestand);
const titel=m=>m.naam.replace(/\.\w+$/,""),nummers=()=>{const m=S.muziek;if(!m)return[];if(!m.nummers?.length)m.nummers=[{t:0,naam:m.naam,bpm:m.bpm,eerste:m.eerste,tekst:m.tekst}];return m.nummers},lied=t=>{const l=nummers().filter(m=>m.t<=t+.02);return l.filter(m=>klaarOp(m)>t).at(-1)||l.at(-1)||nummers()[0]},eindeLied=m=>nummers().filter(o=>o.t>m.t+.02&&klaarOp(o)>klaarOp(m)+.02).reduce((a,o)=>Math.min(a,o.t),audio.duration);
function toonMaat(){if(!audio||!S.muziek)return;const m=lied(streep);for(const[i,v]of[["songbpm",m.bpm],["songtel",rond(m.eerste-basis(m))]])if(document.activeElement!=$(i))$(i).value=v}
const MUZIEK="audio/*,.mp3,.m4a,.wav,.flac,.ogg,.lrc,.srt,.vtt",voegToeKnop=vervang=>kiesBestand(MUZIEK,l=>{$("muziekdialoog").close();openBestanden(l,vervang)},true);
$("muziek").onclick=()=>{if(!audio){voegToeKnop(false);return}toonMuziek();$("muziekdialoog").showModal()};
const leesTijd=s=>{const d=String(s).trim().replace(",",".").split(":").map(Number);return d.some(x=>!isFinite(x)||x<0)?null:d.reduce((a,b)=>a*60+b,0)};
let muziekBezig=false;
function toonMuziek(){$("muzieklijst").replaceChildren(...nummers().map((m,i)=>{const maak=(n,o={},css="")=>{const e=Object.assign(document.createElement(n),o);e.style.cssText=css;return e},k=(n,f)=>maak("button",{textContent:n,disabled:muziekBezig,onclick:()=>muziekKlus(f)});
  const veld=(naam,w,f,breed,na)=>{const l=maak("label",{},"display:flex;gap:6px;align-items:center"),t=maak("input",{type:"text",value:w,disabled:muziekBezig,onchange:()=>f(t)},`width:${breed}px`);t.setAttribute("aria-label",naam);l.append(maak("span",{className:"uitleg",textContent:naam}),t);if(na)l.append(maak("span",{className:"uitleg",textContent:na}));return l};
  const getal=(k,min,max)=>t=>{const v=parseFloat(t.value.replace(",","."));if(!isFinite(v)){t.value=(m[k]||0).toFixed(1);return}muziekKlus(()=>{wijzigMuziek(()=>{m[k]=rond(klem(v,min,max()));if(k=="in")m.uit=Math.min(m.uit||0,m.duur-m.in);if(k=="uit")m.in=Math.min(m.in||0,m.duur-m.uit)});toonMuziek()})};
  const d=maak("div",{className:"rij"},"padding:9px 0;border-bottom:1px solid var(--rand)");
  d.append(maak("b",{textContent:`${i+1}. ${titel(m)}`},"flex:1;overflow:hidden;text-overflow:ellipsis;white-space:nowrap"),maak("span",{className:"uitleg",textContent:`duurt ${klokTekst(m.duur||0,0)}`}),k("Vervangen...",()=>kiesBestand("audio/*,.mp3,.m4a,.wav,.flac,.ogg",f=>muziekKlus(()=>vervangNummer(m,f)))),k("Weghalen",()=>haalNummerWeg(m)),maak("i",{},"flex-basis:100%;height:0"),
    veld("Begint op",klokTekst(m.t),t=>{const v=leesTijd(t.value);if(v==null||v>3600||Math.abs(v-m.t)<.05){t.value=klokTekst(m.t);return}muziekKlus(()=>verzetNummer(m,v))},84),veld("Fade in",(m.in||0).toFixed(1),getal("in",0,()=>m.duur),60,"sec."),veld("Fade out",(m.uit||0).toFixed(1),getal("uit",0,()=>m.duur),60,"sec."),veld("Volume",(m.db||0).toFixed(1),getal("db",-30,()=>6),60,"dB"));return d}))}
async function muziekKlus(f){if(muziekBezig)return;const p=f();if(!p?.then)return;muziekBezig=true;toonMuziek();try{await p}finally{muziekBezig=false;if(audio&&S.muziek)toonMuziek();else $("muziekdialoog").close()}}
/* Rekent uit hoe lang en hoe hard alles samen is. Het geluid zelf blijft los en wordt pas bij het afspelen gemengd. */
function maakMix(){const m=S.muziek;if(!m?.nummers?.length){S.muziek=audio=null;return}const l=m.nummers.sort((a,b)=>a.t-b.t);Object.assign(m,{naam:l[0].bestand,bpm:l[0].bpm,eerste:l[0].eerste});m.delen?.sort((a,b)=>a.t-b.t);
  l.forEach((x,i)=>{if(x.spoor==null){x.spoor=i?1-(l[i-1].spoor||0):0}});const duration=Math.max(...l.map(klaarOp)),st=new Float64Array(Math.floor(duration*10));let druk=false;
  for(const x of l){const g=geluidVan(x).sterkte,k=sterk(x.db),a=Math.round(x.t*10),z=Math.min(st.length,Math.floor(klaarOp(x)*10)),o=Math.round(((x.van||0)+(x.knip||0))*10);for(let i=a;i<z;i++)st[i]+=((g[i-a+o]||0)*k*fade(x,(i-a)/10))**2;if(x.db>0||l.some(y=>overlapt(x,y)))druk=true}
  audio={duration,druk,sterkte:Array.from(st,v=>+Math.sqrt(v).toFixed(5))}}
/* Oudere shows hebben een samengevoegd bestand: elk nummer wordt een strook uit dat bestand, zonder de stilte erachter. */
function maakLos(m){if(!m.nummers?.length)m.nummers=[{t:0,naam:m.naam,bpm:m.bpm,eerste:m.eerste,tekst:m.tekst}];const oud=m.nummers.filter(x=>!x.bestand);if(!oud.length)return;const g=geluiden.get(m.naam),st=g.sterkte;
  oud.forEach((x,k)=>{const slot=Math.min(oud[k+1]?.t??1e9,g.buf.duration),van=Math.round(x.t*10);let i=Math.min(st.length,Math.round(slot*10));const vol=i;while(i>van&&!(st[i-1]>=.0005))i--;x.duur=x.heel=rond(Math.max(0,(vol-i<5?slot:Math.min(slot,(i+4)/10))-x.t));if(i<=van)x.duur=0;if(x.eerste<x.t-.01)x.eerste=rond(x.t+x.eerste);Object.assign(x,{bestand:m.naam,van:x.t,knip:0,in:0,uit:0,db:0})});
  const vol=m.nummers.filter(x=>x.duur>0);if(vol.length)m.nummers=vol;else m.nummers[0].duur=m.nummers[0].heel=rond(g.buf.duration)}
function wijzigMuziek(f){wijzig(()=>{f();maakMix()});if(!S.muziek){strook=null;stopGeluid()}klaarMuziek();if(S.muziek)herstartGeluid()}
const inNummer=(m,t)=>t>=m.t-.01&&t<eindeLied(m)-.01;
function strookWeg(m){strook=null;wijzigMuziek(()=>{S.muziek.delen=(S.muziek.delen||[]).filter(d=>!inNummer(m,d.t));S.muziek.nummers=nummers().filter(x=>x!==m)});meld(`${titel(m)} is weg. Je beelden staan er nog.`)}
function haalNummerWeg(m){if(!confirm(`${titel(m)} weghalen?`))return;strookWeg(m);S.muziek?toonMuziek():$("muziekdialoog").close()}
const schuifNummer=(m,dt)=>{m.t=rond(m.t+dt);m.eerste=rond(m.eerste+dt)};
/* Alles vanaf tijd t opschuiven: nummers (behalve een), songdelen en blokken. */
function opschuiven(t,dt,behalve){for(const x of nummers())if(x!==behalve&&x.t>=t-.01)schuifNummer(x,dt);(S.muziek.delen||[]).forEach(d=>{if(d.t>=t-.01)d.t=rond(d.t+dt)});const s=new Set(S.b.filter(b=>b.t>=t-.05));s.forEach(b=>b.t=rond(Math.max(0,b.t+dt)));if(dt<0)maakPlaats(s)}
function kiesSpoor(m){const bezet=s=>nummers().some(o=>o.spoor==s&&overlapt(m,o));if(bezet(m.spoor)&&!bezet(1-m.spoor))m.spoor=1-m.spoor}
async function vervangNummer(m,f){const x=await leesNummer(f);if(!x){klaarMuziek();return}const volgende=nummers().find(o=>o.t>m.t+.02),over=volgende?rond(m.t+x.duur-volgende.t):0;
  const mee=over>.05&&confirm(`${titel(x)} is ${klokTekst(over)} te lang voor deze plek. OK: de nummers en beelden erna schuiven op. Annuleren: de nummers lopen over elkaar heen.`);
  wijzigMuziek(()=>{const deel=(S.muziek.delen||[]).filter(d=>!inNummer(m,d.t));S.muziek.delen=deel;if(mee)opschuiven(volgende.t,over,m);const slot=volgende?volgende.t:1e9;S.muziek.delen=[...deel,...zoekDelen(geluidVan(x)).map(d=>({...d,t:rond(d.t+m.t)})).filter(d=>d.t<slot)];const plek=nummers().indexOf(m);S.muziek.nummers[plek]={...x,t:m.t,eerste:rond(m.t+x.eerste),spoor:m.spoor,db:m.db||0};kiesSpoor(S.muziek.nummers[plek])});meld(`${titel(m)} is vervangen door ${titel(x)}.`)}
function verzetNummer(m,t){const dt=rond(t-m.t);wijzigMuziek(()=>{if($("muziekmee").checked)opschuiven(m.t,dt);else{const d=(S.muziek.delen||[]).filter(d=>inNummer(m,d.t));schuifNummer(m,dt);d.forEach(d=>d.t=rond(d.t+dt))}kiesSpoor(m)});toonMuziek();meld(`${titel(m)} begint nu op ${klokTekst(t)}.`)}
/* ---- stroken op de tijdlijn ---- */
const NB=19,strookVak=m=>{const twee=nummers().length>1,h=twee?GH/2:GH;return[GY+(twee?m.spoor*h:0)+1,h-3]};
function tekenStroken(c,b,X,x0,t0,t1){const l=nummers();if(l.length>1){c.fillStyle="#10151b";c.fillRect(0,GY,b,GH);c.fillStyle="#232c37";c.fillRect(0,GY+GH/2-1,b,1)}
  for(const m of[...l].sort((p,q)=>(p===strook)-(q===strook))){const a=X(m.t),z=X(klaarOp(m));if(z<0||a>b)continue;const[y,h]=strookVak(m),g=geluidVan(m),kleur=m.spoor?["#1f3f57","#57a8dd"]:["#1d4a33","#4fbf80"],yb=y+NB,hb=h-NB,my=yb+hb/2,k=sterk(m.db),bron0=(m.van||0)+(m.knip||0)-m.t,van=Math.max(0,Math.floor(a)),tot=Math.min(b,Math.ceil(z));
    c.save();c.beginPath();c.rect(a,y,Math.max(2,z-a),h);c.clip();c.globalAlpha=.88;c.fillStyle="#121a21";c.fillRect(a,y,z-a,h);c.globalAlpha=1;c.fillStyle=kleur[0];c.fillRect(a,y,z-a,NB);c.fillStyle=kleur[1];
    for(let x=van;x<tot;x++){const t=(x0+x)/zoom,i0=Math.floor((t+bron0)*200),i1=Math.max(i0+1,Math.floor((t+1/zoom+bron0)*200));let p=0;for(let i=Math.max(0,i0);i<i1&&i<g.pieken.length;i++)p=Math.max(p,g.pieken[i]);p=Math.min(1,p*k*fade(m,t-m.t));c.fillRect(x,my-p*hb/2,1,Math.max(1,p*hb))}
    const tel=60/m.bpm,om=tel*zoom>=9?1:tel*zoom*4>=9?4:16;if(tel*zoom*om>=6)for(let i=Math.ceil((Math.max(t0,m.t)-m.eerste)/tel/om)*om;m.eerste+i*tel<=Math.min(t1,klaarOp(m));i+=om){c.fillStyle=i%4?"#ffffff1c":"#ffffff55";c.fillRect(X(m.eerste+i*tel),yb,1,hb)}
    if(m.in>0||m.uit>0){const pad=(p,q)=>{const n=Math.max(2,Math.min(80,Math.ceil((q-p)*zoom/4)));c.beginPath();for(let i=0;i<=n;i++){const u=p+(q-p)*i/n;c.lineTo(X(m.t+u),yb+2+(1-fade(m,u))*(hb-4))}c.strokeStyle="#fff";c.lineWidth=2;c.stroke();c.lineTo(X(m.t+q),yb);c.lineTo(X(m.t+p),yb);c.closePath();c.fillStyle="#0008";c.fill()};if(m.in>0)pad(0,m.in);if(m.uit>0)pad(m.duur-m.uit,m.duur)}
    c.fillStyle="#eef4fa";c.textAlign="left";c.textBaseline="middle";c.font="600 13px Segoe UI";c.fillText(`${l.length>1?l.indexOf(m)+1+". ":""}${titel(m)}`,Math.max(a,0)+8,y+NB/2+1);
    if(z-a>70){const lx=Math.max(a,0)+6;c.fillStyle="#000a";c.fillRect(lx,y+h-19,56,17);c.fillStyle="#fff";c.font="12px Segoe UI";c.fillText(`${(m.db||0).toFixed(1)} dB`,lx+5,y+h-10)}
    if(z-a>40)for(const hx of[a+Math.max(7,(m.in||0)*zoom),z-Math.max(7,(m.uit||0)*zoom)]){c.fillStyle="#fff";c.fillRect(hx-5,yb+2,10,10);c.fillStyle="#1a222b";c.fillRect(hx-2,yb+5,4,4)}
    c.strokeStyle=m===strook?"#fff":kleur[1];c.lineWidth=m===strook?3:1.5;c.strokeRect(a+.75,y+.75,Math.max(1,z-a-1.5),h-1.5);c.restore();
    if(sleep?.soort=="strook"&&sleep.m===m&&sleep.bewogen){const w={in:`Fade in ${(m.in||0).toFixed(1)} s`,uit:`Fade out ${(m.uit||0).toFixed(1)} s`,db:`${(m.db||0).toFixed(1)} dB`,rechts:klokTekst(klaarOp(m))}[sleep.deel]||klokTekst(m.t);c.font="bold 14px Segoe UI";const br=c.measureText(w).width+16,px=klem({uit:z-m.uit*zoom,rechts:z,in:a+m.in*zoom}[sleep.deel]??Math.max(a,0),0,b-br);c.fillStyle=KLEUR.blauw;c.fillRect(px,yb+16,br,22);c.fillStyle="#fff";c.textAlign="left";c.textBaseline="middle";c.fillText(w,px+8,yb+27)}}}
function opStrook(x,y,t){if(!audio||!S.muziek||y<GY||y>GY+GH)return null;for(const m of[...nummers()].sort((p,q)=>(q===strook)-(p===strook)||q.t-p.t)){const a=m.t*zoom,z=klaarOp(m)*zoom,[y0,h]=strookVak(m);if(x<a-3||x>z+3||y<y0||y>y0+h)continue;let deel="midden";
    if(z-a>40){const greep=y>y0+NB-2&&y<y0+NB+15,li=Math.max(a,vakel.scrollLeft)+6;if(greep&&Math.abs(x-a-Math.max(7,(m.in||0)*zoom))<9)deel="in";else if(greep&&Math.abs(z-Math.max(7,(m.uit||0)*zoom)-x)<9)deel="uit";else if(x-a<6)deel="links";else if(z-x<6)deel="rechts";else if(z-a>70&&y>y0+h-20&&x>li&&x<li+56)deel="db"}return{soort:"strook",m,deel,t}}return null}
function pakStrook(p,e){strook=p.m;gekozen=new Set;toonBlok();const m=p.m;sleep={...p,x:e.clientX,y:e.clientY,bewogen:false,oud:stand2(),was:{...m},nr:new Map(nummers().map(n=>[n,[n.t,n.eerste]])),delen:new Map((S.muziek.delen||[]).map(d=>[d,d.t])),eigen:new Set((S.muziek.delen||[]).filter(d=>inNummer(m,d.t))),blok:new Map(S.b.map(b=>[b,b.t]))};tekenLijn()}
/* Klikt vast aan andere nummers en de streep, en anders op de maat van het nummer eronder. */
function vastStrook(m,t,duur){if(!$("vast").checked)return t;const pt=[0,streep];for(const o of nummers())if(o!==m)pt.push(o.t,klaarOp(o));let best=null,af=8/zoom;for(const p of pt)for(const q of[0,duur]){const d=Math.abs(p-q-t);if(d<af){af=d;best=p-q}}if(best!=null)return best;if(!duur){const tel=60/m.bpm;return m.eerste+Math.round((t-m.eerste)/tel)*tel}
  const nu=nummers().filter(o=>o!==m&&o.t<t+duur&&klaarOp(o)>t).sort((a,b)=>b.t-a.t).find(o=>o.t<=t)||nummers().find(o=>o!==m&&o.t<t+duur&&klaarOp(o)>t);if(!nu)return t;const tel=60/nu.bpm,e=t+sleep.was.eerste-sleep.was.t;return t+nu.eerste+Math.round((e-nu.eerste)/tel)*tel-e}
function sleepStrook(p,e){const s=sleep,m=s.m,w=s.was,los=e.altKey;
  if(s.deel=="in"){const v=(p.t-w.t)*zoom<9?0:p.t-w.t;m.in=rond(klem(v,0,w.duur-(w.uit||0)))}
  else if(s.deel=="uit"){const v=(w.t+w.duur-p.t)*zoom<9?0:w.t+w.duur-p.t;m.uit=rond(klem(v,0,w.duur-(w.in||0)))}
  else if(s.deel=="db"){m.db=Math.round(klem((w.db||0)+(s.y-e.clientY)*.15,-30,6)*10)/10}
  else if(s.deel=="rechts"){let z=los?p.t:vastStrook(m,p.t,0);m.duur=rond(klem(z-w.t,.5,(w.heel??w.duur)-(w.knip||0)));m.uit=Math.min(w.uit||0,m.duur);m.in=Math.min(w.in||0,m.duur-m.uit)}
  else if(s.deel=="links"){const t=rond(klem(los?p.t:vastStrook(m,p.t,0),Math.max(0,w.t-(w.knip||0)),w.t+w.duur-.5));m.t=t;m.knip=rond((w.knip||0)+t-w.t);m.duur=rond(w.duur-(t-w.t));m.in=Math.min(w.in||0,m.duur);m.uit=Math.min(w.uit||0,m.duur-m.in)}
  else{const doel=w.t+p.t-s.t,dt=klem(los?doel:vastStrook(m,doel,w.duur),0,3600-w.duur)-w.t;for(const[n,[t,e1]]of s.nr){const d=n===m||e.shiftKey&&t>=w.t-.01?dt:0;n.t=rond(t+d);n.eerste=rond(e1+d)}for(const[d,t]of s.delen)d.t=rond(t+(s.eigen.has(d)||e.shiftKey&&t>=w.t-.01?dt:0));for(const[b,t]of s.blok)b.t=rond(t+(e.shiftKey&&t>=w.t-.05?dt:0));s.mee=e.shiftKey&&dt?dt:0;
    if(nummers().length>1){const y=e.clientY-vakel.getBoundingClientRect().top;m.spoor=y>GY+GH/2?1:0}}
  maakMix();maakLengte()}
function legStrook(s){if(!s.bewogen){zetStreep(s.t);if(lopend()!=null){if(luisterStart!=null)$("luister").click();else speel()}tekenLijn();return}
  showOud=[...showOud.slice(-79),s.oud];showVerder=[];bewerk=null;if(s.mee<0)maakPlaats(new Set([...s.blok].filter(([,t])=>t>=s.was.t-.05).map(([b])=>b)));if(s.deel=="midden")kiesSpoor(s.m);klaarMuziek();naWijziging();herstartGeluid();
  if(s.deel=="midden"){const o=nummers().find(o=>overlapt(o,s.m));if(o&&!s.m.in&&!s.m.uit&&!o.in&&!o.uit)meld("Deze nummers klinken nu een stukje tegelijk. Trek aan de witte blokjes voor een fade, of klik rechts en kies Vloeiend laten overlopen.")}}
function vloeiend(m){for(const o of nummers())if(overlapt(o,m)){const[a,b]=o.t<m.t?[o,m]:[m,o];if(klaarOp(b)<=klaarOp(a)){b.in=b.uit=Math.min(1,b.duur/3);continue}const d=rond(klaarOp(a)-b.t);a.uit=Math.min(d,a.duur);a.in=Math.min(a.in||0,a.duur-a.uit);b.in=Math.min(d,b.duur);b.uit=Math.min(b.uit||0,b.duur-b.in)}}
function strookMenu(e,p){const m=p.m,t=p.t,doe=f=>()=>wijzigMuziek(f);strook=m;gekozen=new Set;toonBlok();tekenLijn();toonMenu(e,[["Hier spelen",()=>{zetStreep(t);S.b.length?speel():$("luister").click()}],nummers().some(o=>overlapt(o,m))&&["Vloeiend laten overlopen",doe(()=>vloeiend(m))],["Fade out van 5 seconden",doe(()=>{m.uit=Math.min(5,m.duur);m.in=Math.min(m.in||0,m.duur-m.uit)})],["Fades weghalen",doe(()=>{m.in=m.uit=0}),!m.in&&!m.uit],["In tweeen knippen",doe(()=>{const u=rond(t-m.t),n={...kopie(m),t:rond(t),knip:rond((m.knip||0)+u),duur:rond(m.duur-u),in:0,spoor:m.spoor};delete n.tekst;n.uit=Math.min(n.uit||0,n.duur);m.duur=u;m.uit=0;m.in=Math.min(m.in||0,u);S.muziek.nummers.push(n)}),t-m.t<.5||klaarOp(m)-t<.5],["Tijden en volume invullen...",()=>{toonMuziek();$("muziekdialoog").showModal()}],["Wissen (Delete)",()=>strookWeg(m)]])}
$("muziekerbij").onclick=()=>voegToeKnop(false);$("muziekanders").onclick=()=>voegToeKnop(true);
/* Leest een muziekbestand en bewaart het. Geeft een los nummer, of null als het niet lukte. */
async function leesNummer(f){$("muzieknaam").textContent=`${f.name} laden...`;const b=await f.arrayBuffer();let g,bestand;try{g=await ladenVan(b.slice(0))}catch{meld(`${f.name} is niet te lezen. Er is niets veranderd.`,true);return null}
  try{const r=await fetch("/muziek/"+encodeURIComponent(f.name),{method:"POST",headers:{"X-Sleutel":sleutel},body:b});bestand=(await r.json()).naam;if(!bestand)throw 0}catch{meld("De muziek kon niet worden opgeslagen. Er is niets veranderd.",true);return null}
  geluiden.set(bestand,g);const duur=rond(g.buf.duration);return{t:0,naam:f.name,bestand,van:0,knip:0,heel:duur,duur,in:0,uit:0,db:0,bpm:g.bpm,eerste:g.eerste}}
/* Voegt nummers toe, achter de muziek die er al is of op een gekozen plek. Geeft de nieuwe nummers, of null als het niet lukte. */
async function voegMuziek(l,vervang,plek){laadNr++;const nieuw=[],eerst=vervang||!S.muziek||!audio;let t=eerst?0:plek??audio.duration;
  for(const f of l){const m=await leesNummer(f);if(!m){klaarMuziek();return null}m.t=rond(t);m.eerste=rond(t+m.eerste);nieuw.push(m);t+=m.duur;if(t>3600){klaarMuziek();meld("Samen is dit langer dan 60 minuten. Dat is te lang.",true);return null}}
  const delen=nieuw.flatMap(m=>zoekDelen(geluidVan(m)).map(d=>({...d,t:rond(d.t+m.t)})));if(eerst)stopGeluid();
  wijzigMuziek(()=>{if(eerst)S.muziek={naam:"",nummers:nieuw,delen};else{const oud=(S.muziek.delen||[]).filter(d=>plek==null||d.t<plek||d.t>=t);S.muziek.nummers.push(...nieuw);S.muziek.delen=[...oud,...delen]}});if(!eerst&&plek!=null){nieuw.forEach(kiesSpoor);tekenLijn()}$("zoompas").click();
  if(!eerst)meld(`${nieuw.map(titel).join(" en ")} toegevoegd. ${nieuw.length>1?"Het eerste begint":"Het begint"} op ${klokTekst(nieuw[0].t)}.`);return nieuw}
/* Heel lange muziek bewaren we in mono, anders loopt het geheugen vol. */
function naarMono(buf){if(buf.numberOfChannels<2)return buf;const n=buf.length,d=new Float32Array(n),k=buf.numberOfChannels;for(let i=0;i<k;i++){const q=buf.getChannelData(i);for(let j=0;j<n;j++)d[j]+=q[j]/k}const e=new AudioBuffer({length:n,numberOfChannels:1,sampleRate:buf.sampleRate});e.copyToChannel(d,0);return e}
async function ladenVan(b,lang){const c=new OfflineAudioContext(1,1,44100);let buf=await c.decodeAudioData(b);let tot=buf.duration;for(const g of geluiden.values())tot+=g.buf.duration;if(lang||tot>1500){buf=naarMono(buf);for(const g of geluiden.values())g.buf=naarMono(g.buf)}
  const m=ontleed(naarMono(buf).getChannelData(0),buf.sampleRate);return{...m,buf}}
/*ONTLEED*/
function ontleed(x,sr){ // golfvorm (200/s), sterkte (10/s), tempo en eerste tel
  const n=x.length,ph=sr/200,np=Math.floor(n/ph),pieken=new Float32Array(np);let top=1e-6;for(let i=0;i<np;i++){let p=0;for(let j=Math.floor(i*ph),e=Math.floor((i+1)*ph);j<e;j+=2){const v=Math.abs(x[j]);if(v>p)p=v}pieken[i]=p;if(p>top)top=p}for(let i=0;i<np;i++)pieken[i]/=top;
  const hop=sr/100,m=Math.floor(n/hop),bas=new Float64Array(m),rest=new Float64Array(m),k=1-Math.exp(-2*Math.PI*150/sr);let a=0,b=0;for(let i=0;i<m;i++){let s=0,r=0,c=0;for(let j=Math.floor(i*hop),e=Math.floor((i+1)*hop);j<e;j++,c++){a+=k*(x[j]-a);b+=k*(a-b);s+=b*b;const h=x[j]-a;r+=h*h}bas[i]=Math.sqrt(s/c);rest[i]=Math.sqrt(r/c)}
  const ns=Math.floor(m/10),sterkte=[];for(let i=0;i<ns;i++){let s=0;for(let j=0;j<10;j++)s+=bas[i*10+j]**2+rest[i*10+j]**2;sterkte.push(+Math.sqrt(s/10).toFixed(5))}
  const f=new Float64Array(m);for(const[e,w]of[[bas,3],[rest,1]]){let gem=0;for(const v of e)gem+=v/m;gem=gem||1;const o=new Float64Array(m);let sum=0;for(let i=2;i<m;i++)o[i]=Math.max(0,Math.log1p(8*e[i]/gem)-Math.log1p(8*e[i-2]/gem));
    const u=new Float64Array(m);for(let i=0;i<m;i++){sum+=o[i];if(i>=41)sum-=o[i-41];u[i]=0;if(i>=20&&i-20<m)u[i-20]=Math.max(0,o[i-20]-sum/41)}let q=0;for(const v of u)q+=v*v/m;q=Math.sqrt(q)||1;for(let i=0;i<m;i++)f[i]+=w*u[i]/q}
  if(m<600)return{pieken,sterkte,bpm:120,eerste:0};
  const cor=l=>{const i=Math.floor(l),d=l-i;let s=0;for(let j=0;j+i+1<m;j++)s+=f[j]*(f[j+i]*(1-d)+f[j+i+1]*d);return s};let best=-1,ruw=120;
  for(let t=70;t<180;t+=.5){const l=6000/t,s=(cor(l)+cor(2*l)+cor(4*l))*Math.exp(-.5*(Math.log2(t/122)/.7)**2);if(s>best){best=s;ruw=t}}
  const g=new Float64Array(m);for(let i=2;i<m-2;i++)g[i]=.25*f[i-2]+.7*f[i-1]+f[i]+.7*f[i+1]+.25*f[i+2];let w=-1,bpm=ruw,eerste=0;
  for(let t=ruw-1.5;t<ruw+1.5;t+=.02){const p=6000/t,c=Math.floor(m/p)-1;for(let q=0;q<p;q++){let s=0;for(let i=0;i<c;i++)s+=g[Math.floor(q+i*p)];s/=c;if(s>w){w=s;bpm=t;eerste=q/100}}}
  return{pieken,sterkte,bpm:+bpm.toFixed(2),eerste:+eerste.toFixed(2)}}
/*EINDE*/
function klaarMuziek(){if(S.muziek&&nummers().every(m=>geluiden.has(m.bestand)))maakMix();else audio=null;const m=S.muziek,ok=!!audio&&!!m;$("muzieknaam").textContent=ok?`${nummers().length>1?nummers().length+" nummers":titel(nummers()[0])} (${klokTekst(audio.duration,0)})`:"Nog geen muziek";for(const i of["automatisch","luister","songbpm","songtel","opmaat"])$(i).disabled=!ok;$("muziekweg").hidden=!m;if(ok)toonMaat();maakLengte()}
async function laadGeluiden(m){const namen=new Set((m.nummers?.length?m.nummers:[{}]).map(x=>x.bestand||m.naam)),kwijt=[];const lang=(m.nummers||[]).reduce((a,x)=>a+(x.heel||0),0)>1500;for(const n of namen)for(let keer=0;!geluiden.has(n);keer++)try{const r=await fetch(`/muziek/${encodeURIComponent(n)}`,{headers:{"X-Sleutel":sleutel}});if(r.status==404)keer=9;if(!r.ok)throw 0;geluiden.set(n,await ladenVan(await r.arrayBuffer(),lang))}catch{if(keer>3){kwijt.push(n);break}await new Promise(k=>setTimeout(k,1500))}return kwijt}
let laadNr=0;async function haalMuziek(){const nr=++laadNr,m=S.muziek;audio=null;strook=null;if(m){$("muzieknaam").textContent="Muziek laden...";const nodig=new Set([m.naam,...(m.nummers||[]).map(x=>x.bestand)]);for(const n of[...geluiden.keys()])if(!nodig.has(n))geluiden.delete(n);
    const kwijt=await laadGeluiden(m);if(nr!=laadNr||S.muziek!==m)return;if(kwijt.length){m.nummers=(m.nummers||[]).filter(x=>x.bestand&&!kwijt.includes(x.bestand));if(m.nummers.length)meld(`Niet gevonden: ${kwijt.join(", ")}. Voeg dit nummer opnieuw toe.`,true);else{meld("De muziek bij deze show is niet gevonden. Kies het nummer opnieuw.",true);S.muziek=null}}
    if(S.muziek)maakLos(m)}klaarMuziek()}
$("muziekweg").onclick=()=>{laadNr++;stopGeluid();wijzig(()=>{S.muziek=null;audio=null});klaarMuziek()};
function nieuweMaat(w){const m=lied(streep);wijzig(()=>{Object.assign(m,w);if(m===nummers()[0])Object.assign(S.muziek,{bpm:m.bpm,eerste:m.eerste})});document.activeElement?.blur();toonMaat()}
$("songbpm").onchange=e=>{const v=+e.target.value;nieuweMaat(v>=40&&v<=220?{bpm:v}:{})};$("songtel").onchange=e=>{const v=+e.target.value;nieuweMaat(v>=0&&v<60?{eerste:rond(basis(lied(streep))+v)}:{})};
function startGeluid(epoch,vanaf){stopBron();const c=maakCtx();const over=epoch-Date.now()/1000-(c.outputLatency||c.baseLatency||0)-vertraging();if(vanaf>=audio.duration)return;const nul=c.currentTime+Math.max(0,over);if(over<0)vanaf-=over;bron=[];
  for(const m of nummers()){const s=Math.max(m.t,vanaf),z=klaarOp(m);if(z-s<.01)continue;const at=nul+s-vanaf,u0=s-m.t,k=sterk(m.db),b=c.createBufferSource(),g=c.createGain();b.buffer=geluidVan(m).buf;g.gain.value=k*fade(m,u0);
    const punt=(a,e)=>{a=Math.max(a,u0);if(e-a<.005)return;g.gain.setValueAtTime(k*fade(m,a),at+a-u0);for(let i=1;i<=48;i++){const u=a+(e-a)*i/48;g.gain.linearRampToValueAtTime(k*fade(m,Math.min(u,m.duur)),at+u-u0)}};if(m.in>0)punt(0,m.in);if(m.uit>0)punt(m.duur-m.uit,m.duur);
    b.connect(g).connect(audio.druk?begrenzer:bus);b.start(at,(m.van||0)+(m.knip||0)+u0,z-s);bron.push(b)}}
function stopBron(){if(bron){for(const b of bron)try{b.stop()}catch{}bron=null}}function stopGeluid(){stopBron();luisterStart=null;geplandVoor=null;muziekStraks=false}
/* Na een wijziging tijdens het spelen: meteen verder met het nieuwe geluid. */
function herstartGeluid(){if(!bron)return;if(!audio){stopGeluid();return}const t=lopend();if(t==null){if(stand.show&&!losseShow&&!muziekStraks)startGeluid(stand.show.begin,stand.show.seek);return}startGeluid(Date.now()/1000+.08,t+.08)}
$("luister").onclick=()=>{if(stand.loopt){meld("Er loopt al een show.",true);return}const e=Date.now()/1000+.25+Math.max(0,vertraging());startGeluid(e,streep);luisterStart=e-streep};
const lopend=()=>{const n=Date.now()/1000;if(stand.show&&!losseShow){let t=n-stand.show.nul+stand.show.basis;if(stand.show.herhaal&&t>duur())t=stand.show.basis<0?t:(t-stand.show.seek)%stand.show.herhaal+stand.show.seek;return n>=stand.show.begin-.3?t:null}if(luisterStart!=null){const t=n-luisterStart;if(audio&&t<audio.duration)return Math.max(0,t);stopGeluid()}return null};
async function speel(avond){if(!S.b.length){meld("Je show is nog leeg. Klik onderaan beelden aan.",true);return}stopGeluid();if(audio)maakCtx();const tot=audio?audio.duration:duur();let v=streep;if(v>Math.max(tot,duur())-.6)v=0;clearTimeout(bewaarklok);const a=await vraag("speel",{stappen:stappen(tot),vanaf:v,titel:"Show",herhalen:avond!==true&&$("herhaalshow").checked,muziek:!!audio,aanloop:audio?Math.max(0,vertraging()):0});bewaar(!!S.vuil);start(a)}
let startNr=0;
function start(a){startNr++;losseShow=false;stand.show=a.show;stand.loopt=true;if(tekort.size)meld(tekort.size==1?"1 beeld past niet in de tijd en wordt overgeslagen. Het staat rood op de tijdlijn.":`${tekort.size} beelden passen niet in de tijd en worden overgeslagen. Ze staan rood op de tijdlijn.`);if(audio){geplandVoor=a.show.nul;if(a.show.begin-Date.now()/1000>90)muziekStraks=true;else startGeluid(a.show.begin,a.show.seek)}}
$("speel").onclick=()=>speel();$("stop").onclick=()=>{const t=lopend();if(t!=null)streep=Math.max(0,t);stopGeluid();if(stand.loopt)vraag("uit");stand.show=null;tekenLijn()};
$("opmaat").onclick=async()=>{if(!S.b.length)return;if(nummers().length>1){wijzig(()=>{const l=[...S.b].sort((a,b)=>a.t-b.t),aan=$("vast").checked;$("vast").checked=true;const e=l.map(eind),n=l.map(b=>vastOp(b.t));for(let i=1;i<n.length;i++)if(n[i]<=n[i-1])n[i]=n[i-1]+60/lied(n[i-1]).bpm;l.forEach((b,i)=>{const vast=l[i+1]&&l[i+1].t-e[i]<.05;b.t=rond(n[i]);const z=vast?n[i+1]:Math.max(n[i]+.5,vastOp(e[i]));b.seconden=rond(l[i+1]?Math.min(z,n[i+1])-n[i]:z-n[i])});$("vast").checked=aan});return}const a=await vraag("op_maat",{stappen:stappen(),bpm:S.muziek.bpm,eerste:S.muziek.eerste});wijzig(()=>S.b=uitStappen(a.stappen))};
$("automatisch").onclick=async()=>{const tk=S.b.filter(b=>b.karaoke);if(tk.length){if(!confirm("Je songtekst blijft staan. De lege stukken worden gevuld met figuren op de maat; andere blokken verdwijnen. Doorgaan?"))return;let n;wijzig(()=>{S.b=tk;n=vulLeeg(4)});meld(`${n} figuren toegevoegd tussen de tekst.`);return}if(S.b.length&&!confirm("Dit vervangt je huidige show. Met Ctrl+Z kun je terug. Doorgaan?"))return;const a={stappen:[]},alles=[];for(const m of nummers()){const slot=eindeLied(m),q=await vraag("automatisch",{naam:m.naam,sterkte:audio.sterkte.slice(Math.round(m.t*10),Math.round(slot*10)),bpm:m.bpm,eerste:rond(m.eerste-m.t)});a.stappen.push(...q.stappen);alles.push(...uitStappen(q.stappen).map(b=>({...b,t:rond(b.t+m.t),seconden:rond(Math.min(b.seconden,slot-m.t-b.t))})).filter(b=>b.seconden>=.5))}wijzig(()=>{S.b=alles;gekozen=new Set;streep=0});$("zoompas").click();meld(`Show van ${a.stappen.length} beelden gemaakt. Pas aan wat je wilt en druk op Speel.`)};
function vulShows(){const s=$("openshow"),o=(t,v,d)=>{const e=document.createElement("option");e.textContent=t;e.value=v;if(d)e.disabled=true;return e};s.replaceChildren(o("Show openen...",""),o("Nieuwe lege show","\0"),...D.sjablonen.map(n=>o("Aftelshow: "+n,n)),...(D.shows.length?[o("Bewaard:","",true)]:[]),...D.shows.map(n=>o(n,n)));s.selectedIndex=0;toonNaam()}
/* Openen, opslaan onder dezelfde naam en verwijderen */
function toonNaam(){const o=$("openshow").options[0];if(o)o.textContent=S.naam?`${S.naam}${S.vuil?" (niet opgeslagen)":""}`:"Show openen...";$("opslaan").classList.toggle("aan",!!S.vuil)}
async function openShow(n){if(S.b.length&&S.vuil&&!confirm("Je laatste wijzigingen zijn nog niet opgeslagen. Toch een andere show openen?"))return;const a=n=="\0"?{stappen:[],muziek:null}:await vraag("open",{naam:n});stopGeluid();wijzig(()=>{S.b=uitStappen(a.stappen);gekozen=new Set;streep=0});S.naam=D.shows.includes(n)?n:null;toonNaam();S.muziek=a.muziek;$("songtekst").value=a.muziek?.tekst||"";await haalMuziek();bewaar(false);$("zoompas").click()}
async function slaOp(naam){if(!S.b.length){meld("De show is nog leeg.");return}
  let zelfde=naam&&naam==S.naam;if(!naam){naam=prompt("Naam van je show:",S.naam||"");if(!naam?.trim())return}
  const v=()=>vraag("bewaar_als",{naam,stappen:stappen(),muziek:S.muziek,vervang:zelfde});let a=await v();
  if(a.bestaat){if(a.bestaat!=S.naam&&!confirm(`Er is al een show "${a.bestaat}". Vervangen?`))return;zelfde=true;a=await v()}
  S.naam=a.naam;D.shows=a.shows;vulShows();bewaar(false);meld(`Opgeslagen als ${a.naam}.`)}
function toonShows(){const knop=(t,f)=>{const e=document.createElement("button");e.textContent=t;e.onclick=f;return e},rij=(naam,n,...extra)=>{const d=document.createElement("div");d.className="rij";d.style.padding="6px 0";const b=document.createElement("b");b.textContent=naam;b.style.flex=1;d.append(b);if(S.b.length)d.append(knop("Ervoor",()=>plakShow(n,true)),knop("Erna",()=>plakShow(n,false)));d.append(...extra);return d};
  $("showlijst").replaceChildren(...D.shows.map(n=>rij(n,n,knop("Openen",()=>{$("showdialog").close();openShow(n)}),knop("Exporteren",()=>exporteer({naam:n})),knop("Verwijderen",async()=>{if(!confirm(`Show "${n}" verwijderen?`))return;const a=await vraag("verwijder_show",{naam:n});D.shows=a.shows;if(S.naam==n){S.naam=null;bewaar()}vulShows();toonShows();meld(`${n} is verwijderd.`)}))),...(S.b.length?D.sjablonen.map(n=>rij("Aftelshow: "+n,n)):[]));if(!$("showlijst").children.length)$("showlijst").textContent="Je hebt nog geen shows opgeslagen."}
/* Een show met alle muziek in een bestand (.lasershow is een gewone zip). */
async function exporteer(d){meld("Bestand maken...");const r=await fetch("/exporteer",{method:"POST",headers:{"X-Sleutel":sleutel},body:JSON.stringify(d)}).catch(()=>null);if(!r){meld("Het programma op de computer reageert niet. Start het opnieuw.",true);return}
  if(/json/.test(r.headers.get("Content-Type"))){meld((await r.json()).fout,true);return}const b=await r.blob(),a=document.createElement("a");a.href=URL.createObjectURL(b);a.download=d.naam.replace(/[^\p{L}\p{N} ._-]/gu,"")+".lasershow";a.click();setTimeout(()=>URL.revokeObjectURL(a.href),60000);meld(`${a.download} staat bij je downloads (${(b.size/1e6).toFixed(1)} MB).`)}
async function importeer(f){meld(`${f.name} importeren...`);const r=await fetch("/importeer/"+encodeURIComponent(f.name),{method:"POST",headers:{"X-Sleutel":sleutel},body:f}).catch(()=>null),a=r?await r.json():{fout:"Het programma op de computer reageert niet. Start het opnieuw."};if(a.fout){meld(a.fout,true);return}D.shows=a.shows;vulShows();if($("showdialog").open)$("showdialog").close();ga("show");await openShow(a.naam);meld(`${a.naam} is toegevoegd aan je shows.`)}
$("showuit").onclick=()=>{if(!S.b.length){meld("De show is nog leeg.");return}exporteer({naam:S.naam||"Mijn show",stappen:stappen(),muziek:S.muziek})};$("showin").onclick=()=>kiesBestand(".lasershow,.zip",importeer);
/* Twee shows achter elkaar: beelden schuiven op en de nummers van allebei blijven losse stroken. */
async function plakShow(naam,ervoor){if(S.vuil&&S.naam&&confirm(`Eerst je wijzigingen in "${S.naam}" opslaan?`))await slaOp(S.naam);
  $("showdialog").close();stopGeluid();meld("Shows samenvoegen...");
  const a=await vraag("open",{naam}),ander={b:uitStappen(a.stappen),m:a.muziek,naam},mijn={b:kopie(S.b),m:S.muziek,naam:S.naam||"mijn show"};
  for(const d of[mijn,ander]){if(d.m){if((await laadGeluiden(d.m)).length){meld("De muziek van een van de shows is niet gevonden. Er is niets veranderd.",true);return}maakLos(d.m)}d.beeld=d.b.reduce((m,b)=>Math.max(m,eind(b)),0)}
  const[een,twee]=ervoor?[ander,mijn]:[mijn,ander],af=$("muziekaf").checked,lengte=d=>Math.max(d.beeld,...(d.m?.nummers||[]).map(klaarOp)),bij=rond(af?een.beeld:lengte(een)),tot=bij+lengte(twee);
  let muziek=null;if(een.m||twee.m){if(tot>3600){meld("Samen is dit langer dan 60 minuten. Dat is te lang voor een show met muziek.",true);return}
    const delen=d=>d.m?.delen?.length?d.m.delen:[{t:0,naam:d.naam}],liedjes=(d,t)=>(d.m?.nummers||[]).map(m=>({...kopie(m),t:rond(m.t+t),eerste:rond(m.eerste+t)}));
    const eerst=liedjes(een,0).filter(m=>m.t<bij-.1);if(af)for(const m of eerst)if(klaarOp(m)>bij){m.duur=rond(bij-m.t);m.uit=Math.min(1.5,m.duur);m.in=Math.min(m.in||0,m.duur-m.uit)}
    const alle=[...eerst,...liedjes(twee,bij)];if(alle.length)muziek={naam:alle[0].bestand,bpm:alle[0].bpm,eerste:alle[0].eerste,nummers:alle,delen:[...delen(een).filter(x=>x.t<bij-.01),...delen(twee).map(x=>({...x,t:rond(x.t+bij)}))]}}
  if(mijn.b.some(b=>b.middernacht))ander.b.forEach(b=>delete b.middernacht);
  twee.b.forEach(b=>b.t=rond(b.t+bij));S.b=[...een.b,...twee.b];showOud=[];showVerder=[];S.naam=null;S.muziek=muziek;gekozen=new Set;streep=0;$("songtekst").value="";
  naWijziging();await haalMuziek();$("zoompas").click();meld(`${twee.naam} begint op ${klokTekst(bij)}. Sla het resultaat op onder een nieuwe naam.`)}
$("openshow").onchange=e=>{const n=e.target.value;e.target.selectedIndex=0;e.target.blur();if(n)openShow(n)};$("beheer").onclick=()=>{toonShows();$("showdialog").showModal()};$("opslaan").onclick=()=>slaOp(S.naam);
$("bewaarals").onclick=()=>slaOp();
/* Klaarzetten: de show begint vanzelf, zodat het gekozen punt precies op het gekozen moment valt. */
let nulPunt=null;
const nulBlokTijd=()=>S.b.find(b=>b.middernacht)?.t??nulPunt,datumVeld=d=>new Date(d-d.getTimezoneOffset()*6e4).toISOString().slice(0,19);
const vastBegin=()=>$("nulbegin").checked,nieuwjaar=()=>new Date(new Date().getFullYear()+1,0,1);
function nulSoort(){const v=vastBegin();$("nulrij").hidden=v;$("nultijdnaam").textContent=v?"De show begint om":"Moment van 0:00";nulKijk()}
$("nulbegin").onchange=$("nulnul").onchange=()=>{const oud=nieuwjaar(),tien=new Date(oud-6e5),d=+new Date($("nultijd").value);if(vastBegin()&&d==+oud)$("nultijd").value=datumVeld(tien);if(!vastBegin()&&d==+tien)$("nultijd").value=datumVeld(oud);nulSoort()};
function nulKijk(){const v=vastBegin(),n=v?0:leesTijd($("nulop").value),d=new Date($("nultijd").value),l=Math.max(duur(),audio?audio.duration:0);let goed=n!=null&&(v||$("nulop").value.trim()!="")&&!isNaN(d)&&n<=l&&S.b.length>0;
  const nu=Date.now(),b=new Date(d-n*1000),dag=x=>x.toLocaleDateString(taalNu=="nl"?"nl-NL":"en-GB",{weekday:"long",day:"numeric",month:"long"}),uur=x=>x.toLocaleTimeString("nl-NL");
  if(!S.b.length)$("nuluitleg").textContent="De show is nog leeg.";else if(!goed)$("nuluitleg").textContent=n>l?"Het punt 0:00 ligt buiten je show.":"Vul in waar 0:00 op de tijdlijn valt.";else if(d<=nu){goed=false;$("nuluitleg").textContent="Dat moment is al voorbij. Kies een latere tijd."}
  else if(v)$("nuluitleg").textContent=`De show begint ${dag(b)} om ${uur(b)} en duurt ${klokTekst(l,0)}.`;else $("nuluitleg").textContent=b<nu?`De show had al moeten beginnen en springt meteen naar het goede punt. 0:00 is op ${dag(d)} om ${uur(d)}.`:`De show begint ${dag(b)} om ${uur(b)}, ${klokTekst(n,0)} voor 0:00.`;
  const x=goed&&S.b.find(b=>b.t<=n+.05&&eind(b)>n+.05);$("nulbeeld").textContent=goed&&!v?x?`Op 0:00 zie je: ${tr(naamVan(x))}`:"Op 0:00 is het donker.":"";$("nulstart").disabled=!goed;return goed?n:null}
$("klaarzetten").onclick=()=>{const t=nulBlokTijd(),nu=new Date;$("nulop").value=t==null?"":klokTekst(t);if(!$("nultijd").value||new Date($("nultijd").value)<=nu)$("nultijd").value=datumVeld(nieuwjaar());if(!$("nuldialoog").gekozen)$(t==null?"nulbegin":"nulnul").checked=true;$("nuldialoog").gekozen=true;if(vastBegin()&&+new Date($("nultijd").value)==+nieuwjaar())$("nultijd").value=datumVeld(new Date(nieuwjaar()-6e5));nulSoort();$("nuldialoog").showModal()};
$("klaarboven").onclick=()=>$("klaarzetten").click();$("nulop").oninput=$("nultijd").oninput=nulKijk;$("nulstreep").onclick=()=>{$("nulop").value=klokTekst(streep);nulKijk()};$("nultien").onclick=()=>{$("nulop").value="10:00.0";nulKijk()};
$("nulstart").onclick=async()=>{const n=nulKijk();if(n==null)return;if(vastBegin()){await middernacht(null,0);$("nuldialoog").close();return}nulPunt=n;const b=S.b.find(b=>Math.abs(b.t-n)<.06);if(b&&!b.middernacht)wijzig(()=>{S.b.forEach(x=>delete x.middernacht);b.middernacht=true});await middernacht(null,b?b.t:n);$("nuldialoog").close()};
async function middernacht(oefenen,nul=nulBlokTijd()){stopGeluid();if(audio)maakCtx();const a=await vraag("middernacht",{stappen:stappen(audio?audio.duration:0),feest:$("feest").checked,oefenen,nul,tijd:new Date($("nultijd").value)/1000});a.show.klaar=oefenen==null;start(a);if(oefenen==null)meld("De show staat klaar. Laat dit venster open en gebruik geen andere knoppen.");if(oefenen==null)accuMelding()}
const accuMelding=()=>{if(stand.accu)setTimeout(()=>meld("Let op: je laptop draait op de accu. Sluit de lader aan.",true),3600)};
$("oefen15").onclick=()=>middernacht(-15);
/* Vangnet: loopt de show, maar is er om wat voor reden ook geen muziek, dan start die alsnog op de goede plek. */
elke(1000,()=>{if(!stand.show||losseShow||!audio||bron||muziekStraks||luisterStart!=null||meting)return;const t=lopend();if(t!=null&&t>.5&&t<audio.duration-1)startGeluid(Date.now()/1000+.08,t+.08)});
/* Muziek pas vlak voor het begin inplannen: de geluidsklok loopt over uren niet precies gelijk met de computerklok. */
elke(1000,()=>{const s=stand.show;if(muziekStraks&&s&&s.begin-Date.now()/1000<90){muziekStraks=false;startGeluid(s.begin,s.seek)}});

/* ---- instellen ---- */
let formaatklok,formaatVast=0;const toonFormaat=v=>{document.querySelectorAll(".formaat").forEach(e=>e.value=v);document.querySelectorAll(".formaattekst").forEach(e=>e.textContent=v)};
document.querySelectorAll(".formaat").forEach(e=>e.oninput=()=>{toonFormaat(e.value);formaatVast=Date.now()+6000;clearTimeout(formaatklok);formaatklok=setTimeout(()=>vraag("formaat",{formaat:+e.value}),400)});
/* Vertraging van de speaker: de muziek start zoveel eerder. */
function zetSpeaker(v,start=true){v=Math.round(klem(+v||0,-1,3)*100)/100;$("vertraging").value=v;$("speakerschuif").value=v;$("speakertekst").textContent=v.toFixed(2)+" s";$("speakerknop").textContent=`Speaker: ${v.toFixed(2)} s`;try{localStorage.vertraging=v}catch{}if(start&&bron)herstartGeluid()}
$("vertraging").onchange=e=>zetSpeaker(e.target.value);$("speakerschuif").oninput=e=>zetSpeaker(e.target.value,false);$("speakerschuif").onchange=e=>zetSpeaker(e.target.value);{let v=0;try{v=localStorage.vertraging}catch{}zetSpeaker(v,false)}
$("speakerknop").onclick=$("speakermeet").onclick=()=>{$("speakeruitslag").textContent="";$("speakerdialoog").showModal()};
let meting=null;const TIKTIJD=1.2;
function meetStop(){if(!meting)return;const m=meting;meting=null;clearTimeout(m.klok);m.bronnen.forEach(o=>{try{o.stop()}catch{}});$("speakerstart").hidden=false;$("speakertik").hidden=true;return m}
$("speakerstart").onclick=()=>{stopGeluid();if(stand.show&&!losseShow)vraag("uit");const c=maakCtx(),nu=c.currentTime+1.5,g=c.createGain();g.gain.value=.7;g.connect(c.destination);const bronnen=[];for(let i=0;i<12;i++){const o=c.createOscillator(),e=c.createGain(),t=nu+i*TIKTIJD;o.frequency.value=i%4?1100:1650;e.gain.setValueAtTime(0,t);e.gain.linearRampToValueAtTime(1,t+.002);e.gain.exponentialRampToValueAtTime(.001,t+.07);o.connect(e).connect(g);o.start(t);o.stop(t+.09);bronnen.push(o)}
  meting={nul:performance.now()/1000+nu-c.currentTime+(c.outputLatency||c.baseLatency||0),tikken:[],bronnen};meting.klok=setTimeout(meetKlaar,(1.5+12*TIKTIJD)*1000+700);$("speakerstart").hidden=true;$("speakertik").hidden=false;$("speakertik").focus();$("speakeruitslag").textContent="Luister en tik mee..."};
function meetTik(e){if(!meting)return;e.preventDefault();const d=e.timeStamp/1000-meting.nul,n=Math.round((d-.4)/TIKTIJD);if(n<0||n>11)return;meting.tikken.push([n,d-n*TIKTIJD]);$("speakertik").textContent=`${meting.tikken.length}`}
$("speakertik").onpointerdown=meetTik;$("speakerdialoog").addEventListener("keydown",e=>{if(meting&&e.key==" "&&!e.repeat)meetTik(e)});$("speakerdialoog").addEventListener("keyup",e=>{if(meting&&e.key==" ")e.preventDefault()});$("speakerdialoog").addEventListener("close",meetStop);
function meetKlaar(){const m=meetStop();$("speakertik").textContent="Tik hier (spatie)";if(!m)return;const l=m.tikken.filter(([n])=>n>1).map(x=>x[1]).sort((a,b)=>a-b);if(l.length<5){$("speakeruitslag").textContent="Te weinig tikken gehoord. Probeer het nog een keer.";return}
  const mid=l[l.length>>1],af=l.map(x=>Math.abs(x-mid)).sort((a,b)=>a-b)[l.length>>1];if(af>.07){$("speakeruitslag").textContent="Je tikken liepen te ver uiteen. Probeer het nog een keer.";return}zetSpeaker(Math.max(0,mid));$("speakeruitslag").textContent=`Gemeten: ${Math.max(0,mid).toFixed(2)} seconden. Dit staat nu ingesteld.`}
$("inlaser").onclick=async()=>{const a=await vraag("in_laser",{stappen:stappen()});if(confirm(`De laser krijgt een programma van ${a.beelden} beelden.${a.overgeslagen?` ${a.overgeslagen} beelden gaan niet mee (tekst, tekeningen of effecten).`:""}\nDit vervangt het programma dat nu in de laser staat. Doorgaan?`)){stopGeluid();vraag("in_laser",{stappen:stappen(),doen:true})}};
let klaar=false;$("afsluiten").onclick=async()=>{klaar=true;stopLive();stopGeluid();await vraag("stop");document.body.innerHTML='<p style="padding:40px;font-size:20px">De laser gaat uit en het programma stopt. Controleer of de laser donker is. Je kunt dit venster sluiten.</p>'};
/* Edge mag dit venster niet in slaap zetten terwijl een show uren klaarstaat, en per ongeluk sluiten vraagt eerst om bevestiging. */
try{navigator.locks?.request("laserbediening",{mode:"shared"},()=>new Promise(()=>{}))}catch{}
addEventListener("beforeunload",e=>{if(!klaar&&klaarVoor()>1){e.preventDefault();e.returnValue=""}});
addEventListener("pagehide",()=>{if(!klaar)navigator.sendBeacon("/dicht?s="+encodeURIComponent(sleutel),JSON.stringify({venster:"@@VENSTER@@"}))});

/* ---- avond: afspeellijst, telefoon en gasten ---- */
/* De lijst speelt van boven naar beneden, met figuren ertussen. Een show met een vaste tijd begint precies dan; alles wat erboven staat vult de tijd tot dat moment. */
let AV={lijst:[],tussen:20,herhaal:true,berichten:true},AR={loopt:false},avInfo={},avKlok,avBezig=false;
const KNIP=40,avTijd=s=>s==null?"":klokTekst(s,0),avNu=()=>Date.now()/1000;
const bewaarAvond=()=>{vraag("avond",AV);tekenAvond()},houAR=()=>{try{sessionStorage.avond=JSON.stringify(AR)}catch{}};
/* Eerstvolgende keer dat de klok deze tijd aanwijst. Tot 8 uur geleden telt als voorbij. */
function vastMoment(r){const[u,m]=r.vast.tijd.split(":").map(Number),d=new Date;d.setHours(u,m,0,0);let t=d/1000;const nu=avNu();if(t<nu-8*3600)t+=86400;else if(t>nu+16*3600)t-=86400;return t}
const vastBeginT=r=>vastMoment(r)-(r.vast.soort=="nul"?avInfo[r.naam]?.nul||0:0);
const volgendeVast=()=>{for(let i=AR.seg;i<AV.lijst.length;i++){const r=AV.lijst[i];if(r.vast)return{i,r,begin:vastBeginT(r)}}return null};
function volgendeGewone(){if(AR.sprong!=null)return AR.sprong;const v=volgendeVast(),tot=v?v.i:AV.lijst.length;if(AR.volg<tot)return AR.volg;if(AV.herhaal&&tot>AR.seg){AR.volg=AR.seg;return AR.volg}return null}
async function openStil(n){const a=await vraag("open",{naam:n});stopGeluid();showOud=[];showVerder=[];S.b=uitStappen(a.stappen);gekozen=new Set;streep=0;S.naam=D.shows.includes(n)?n:null;S.muziek=a.muziek;$("songtekst").value=a.muziek?.tekst||"";bewerk=null;naWijziging();await haalMuziek();bewaar(false);if(tab=="show")$("zoompas").click()}
async function startAvond(){if(AR.loopt)return;if(!AV.lijst.length){meld("Zet eerst shows in de lijst.",true);return}if(S.b.length&&S.vuil&&!confirm("Je laatste wijzigingen zijn nog niet opgeslagen. Toch een andere show openen?"))return;
  if(klaarVoor()>1&&!confirm("Je show staat klaar en stopt dan. Toch doorgaan?"))return;await haalInfo();stopGeluid();stopLive();stand.show=null;maakCtx();let seg=0;AV.lijst.forEach((r,i)=>{if(r.vast&&vastBeginT(r)<avNu()-2)seg=i+1});if(seg>=AV.lijst.length)seg=0;
  const vanaf=AR.pauze!=null&&AR.pauze>=seg?AR.pauze:seg;AR={loopt:true,seg,volg:vanaf,fase:"tussen",sinds:0,nu:null,sprong:null};await naarTussen(true);accuMelding();avTik()}
async function naarTussen(direct){AR.fase="tussen";AR.nu=null;AR.sinds=direct?avNu()-AV.tussen:avNu();AR.gestart=avNu();houAR();await vraag("tussen",{berichten:AV.berichten});tekenAvond()}
function pauzeer(t){if(!AR.loopt)return;AR={loopt:false,pauze:AR.fase=="show"?AR.nu:AR.volg};houAR();tekenAvond();if(t)meld(t)}
async function stopAvond(){pauzeer();stopGeluid();await vraag("uit")}
/* Muziek zacht laten verdwijnen als een show halverwege stopt. */
async function fadeWeg(){if(bron&&ctx){regelaar.gain.setTargetAtTime(0,ctx.currentTime,.5);await slaap(1800)}stopGeluid();if(regelaar){regelaar.gain.cancelScheduledValues(0);regelaar.gain.setValueAtTime(volume(),ctx.currentTime)}}
async function avShow(i){const r=AV.lijst[i];AR.sprong==i?AR.sprong=null:AR.volg=i+1;await openStil(r.naam);if(!AR.loopt)return;streep=0;await speel(true);Object.assign(AR,{fase:"show",nu:i,sinds:avNu(),einde:stand.show?.einde??0,gezien:false,knip:false});houAR();tekenAvond()}
async function avVast(v){await openStil(v.r.naam);if(!AR.loopt)return;const nul=v.r.vast.soort=="nul"?nulBlokTijd()??0:0;let tijd=vastMoment(v.r);if(nul==0)tijd=Math.max(tijd,avNu()+4);AR.seg=AR.volg=v.i+1;AR.sprong=null;
  if(audio)maakCtx();const a=await vraag("middernacht",{stappen:stappen(audio?audio.duration:0),feest:true,nul,tijd});a.show.klaar=true;start(a);Object.assign(AR,{fase:"show",nu:v.i,sinds:avNu(),einde:a.show.einde,gezien:false,knip:false,wacht:a.show.begin});houAR();tekenAvond()}
async function avTik(){if(!AR.loopt||avBezig||klaar)return;avBezig=true;try{const nu=avNu(),v=volgendeVast();
  if(AR.fase=="show"){if(stand.show){AR.gezien=true;AR.einde=stand.show.einde;if(v&&v.i!=AR.nu&&nu>v.begin-KNIP){AR.knip=true;await fadeWeg();await naarTussen()}return}
    if(!AR.gezien&&nu-AR.sinds<5)return;if(nu<AR.einde-1.5&&!AR.knip){pauzeer("De avond staat op pauze.");return}await naarTussen();return}
  if(!stand.tussen&&nu-AR.gestart>6){pauzeer("De avond staat op pauze.");return}
  if(v&&nu>=v.begin-KNIP+4){await avVast(v);return}
  const n=volgendeGewone();if(n==null&&!v){if(!AV.herhaal||!AV.lijst.length){await stopAvond();AR.pauze=null;meld("De afspeellijst is klaar.")}return}
  if(n!=null&&nu-AR.sinds>=AV.tussen&&(!v||v.begin-nu>90))await avShow(n)}
  catch(e){if(AR.loopt){const n=AR.volg;meld(`Overgeslagen: ${AV.lijst[Math.max(0,n-1)]?.naam||""}`,true);try{await naarTussen()}catch{}}}finally{avBezig=false}}
async function avVolgende(){if(!AR.loopt)return;if(AR.wacht>avNu()&&AR.fase=="show"&&stand.show?.klaar){meld("De show met de vaste tijd staat al klaar.");return}if(AR.fase=="show"){AR.knip=true;await fadeWeg();await naarTussen(true)}else AR.sinds=0;avTik()}
async function avSpeel(i){if(AV.lijst[i]?.vast)return;if(!AR.loopt)await startAvond();if(!AR.loopt)return;AR.sprong=i;await avVolgende()}
async function haalInfo(){avInfo=(await vraag("show_info")).shows;tekenAvond()}
/* Teken de lijst */
function tekenAvond(){const k=(t,f,u,l)=>{const b=document.createElement("button");b.textContent=t;b.disabled=!!u;b.onclick=f;if(l){b.title=l;b.setAttribute("aria-label",l)}return b},v=AR.loopt?volgendeVast():null,straks=AR.loopt?volgendeGewone():null;
  $("avstart").textContent=AR.loopt?"Pauze":AR.pauze!=null?"Verder met de avond":"Start de avond";$("avstart").classList.toggle("hoofd",!AR.loopt);$("avvolgende").disabled=!AR.loopt;
  if(!$("avlijst").contains(document.activeElement)||document.activeElement.tagName=="BUTTON")$("avlijst").replaceChildren(...AV.lijst.map((r,i)=>{const d=document.createElement("div");d.className="avrij"+(AR.loopt&&AR.nu===i?" nu":"");const info=avInfo[r.naam],b=document.createElement("b"),s=document.createElement("span"),sel=document.createElement("select"),t=document.createElement("input");b.textContent=r.naam;s.className="uitleg";s.textContent=info?avTijd(info.duur):"niet gevonden";
    for(const[w,n]of[["","Na de vorige"],["begin","Begint om"],["nul","0:00 valt om"]]){const o=document.createElement("option");o.value=w;o.textContent=n;if(w=="nul"&&info?.nul==null)o.disabled=true;sel.append(o)}sel.value=r.vast?.soort||"";sel.setAttribute("aria-label","Wanneer");sel.onchange=()=>{r.vast=sel.value?{soort:sel.value,tijd:r.vast?.tijd||(sel.value=="nul"?"00:00":"23:50")}:null;sel.blur();bewaarAvond()};
    t.type="time";t.value=r.vast?.tijd||"";t.hidden=!r.vast;t.setAttribute("aria-label","Tijd");t.onchange=()=>{if(t.value){r.vast.tijd=t.value;t.blur();bewaarAvond()}};const wissel=j=>{[AV.lijst[i],AV.lijst[j]]=[AV.lijst[j],AV.lijst[i]];bewaarAvond()},vastL=AR.loopt;
    d.append(b,s,sel,t,k("\u25B6",()=>avSpeel(i),!!r.vast,"Nu spelen"),k("\u2191",()=>wissel(i-1),!i||vastL,"Omhoog"),k("\u2193",()=>wissel(i+1),i==AV.lijst.length-1||vastL,"Omlaag"),k("\u2715",()=>{AV.lijst.splice(i,1);bewaarAvond()},vastL,"Uit de lijst"));return d}));
  if(!AV.lijst.length)$("avlijst").textContent="De lijst is leeg. Voeg hierboven shows toe.";$("avkies").replaceChildren(...["",...D.shows,...D.sjablonen].map(n=>{const o=document.createElement("option");o.value=n;o.textContent=n?(D.sjablonen.includes(n)?"Aftelshow: "+n:n):"Show toevoegen...";return o}));$("avkies").disabled=AR.loopt;
  const nu=!AR.loopt?"":AR.fase=="show"?AV.lijst[AR.nu]?.naam:"Figuren en berichten",st=v&&(straks==null||v.begin-avNu()<90)?`${v.r.naam} (${new Date(v.begin*1000).toLocaleTimeString("nl-NL",{hour:"2-digit",minute:"2-digit"})})`:straks!=null?AV.lijst[straks]?.naam:"";$("avnu").textContent=nu?`Nu: ${nu}`:"Er speelt niets";$("avstraks").textContent=AR.loopt&&st?`Straks: ${st}`:"";
  vraag("avond_stand",{loopt:AR.loopt,tekst:nu||null,straks:st||null,nu:AR.loopt?AR.nu:null,volume:+$("volume").value,lijst:AV.lijst.map(r=>({naam:r.naam,duur:avInfo[r.naam]?.duur,vast:r.vast?.tijd||null}))}).catch(()=>{});toonPlan()}
/* Hoe laat ongeveer wat speelt */
function toonPlan(){const l=AV.lijst.filter(r=>r.vast).map(r=>`${r.naam}: ${r.vast.soort=="nul"?"0:00 valt om":"begint om"} ${r.vast.tijd}, begint dus om ${new Date(vastBeginT(r)*1000).toLocaleTimeString("nl-NL")}`);$("avplan").textContent=l.join("\n")}
$("avstart").onclick=()=>AR.loopt?stopAvond():startAvond();$("avvolgende").onclick=avVolgende;$("avkies").onchange=e=>{const n=e.target.value;e.target.blur();if(n){AV.lijst.push({naam:n,vast:null});bewaarAvond()}};
$("avtussen").onchange=e=>{AV.tussen=klem(+e.target.value||0,5,600);e.target.value=AV.tussen;bewaarAvond()};$("avherhaal").onchange=e=>{AV.herhaal=e.target.checked;bewaarAvond()};$("avberichten").onchange=e=>{AV.berichten=e.target.checked;bewaarAvond()};
/* Opdrachten van de telefoon */
async function telefoonDoet(o){const f={start:startAvond,pauze:stopAvond,volgende:avVolgende,speel:()=>avSpeel(o.i),donker:async()=>{pauzeer();stopGeluid();await vraag("donker")},figuren:async()=>{pauzeer();stopGeluid();await vraag("tussen",{berichten:true})},berichtnu:async()=>{if(!AR.loopt&&!stand.loopt)await vraag("tussen",{eenmalig:true})},volume:()=>{$("volume").value=o.v;zetVolume();tekenAvond()}}[o.wat];if(f)try{await f()}catch{}}
/* Telefoon en gasten */
function tekenQR(cv,l){const n=l.length+8,m=Math.max(4,Math.floor(560/n));cv.width=cv.height=n*m;const c=cv.getContext("2d");c.fillStyle="#fff";c.fillRect(0,0,cv.width,cv.height);c.fillStyle="#000";l.forEach((r,y)=>[...r].forEach((v,x)=>{if(v=="1")c.fillRect((x+4)*m,(y+4)*m,m,m)}))}
let telInfo={},oudBezoek=false;function toonTelefoon(i){telInfo=i;$("telaan").checked=i.aan;$("telaan").disabled=false;telStatus();$("telvak").hidden=!i.beheer;$("telgeen").hidden=!i.aan||!!i.beheer;if(!i.beheer)return;tekenQR($("telqr"),i.qr);tekenQR($("gastqr"),i.gastqr);$("teladres").textContent=i.beheer;$("gastadres").textContent=i.gast;$("gastopen").checked=i.open;$("telkeus").hidden=i.adressen.length<2;$("telkeus").replaceChildren(...i.adressen.map(a=>{const o=document.createElement("option");o.value=o.textContent=a;o.selected=a==i.adres;return o}))}
/* Komt een telefoon er wel door? */
function telStatus(){const i=telInfo,dicht=i.firewall===false,ok=stand.bezoek;$("telwacht").hidden=i.aan||i.firewall!==false;$("telregel").hidden=i.aan||!i.firewall;$("telstatus").hidden=!i.aan;$("telfix").hidden=ok||!dicht;$("telstatust").textContent=ok?"Je telefoon is verbonden":dicht?"Windows houdt telefoons tegen":"Klaar om te scannen";$("telstatust").style.color=ok?"var(--groen)":dicht?"var(--rood)":"";
  $("telstatusu").textContent=ok?"":dicht?"De firewall staat dicht. Klik op Toegang instellen en kies Ja.":"Opent de pagina niet? Kijk of je telefoon op dezelfde wifi zit en niet op 4G of 5G, en niet op een gastnetwerk. Een andere virusscanner of een laptop van je werk kan het ook tegenhouden."}
$("telfix").onclick=()=>telefoon({firewall:"toestaan"});$("telregel").onclick=()=>telefoon({firewall:"weghalen"});
const telefoon=async d=>{$("telaan").disabled=true;if(d.aan||d.firewall)meld("Even wachten. Vraagt Windows om toestemming, kies dan Ja.");try{toonTelefoon(await vraag("telefoon",d))}catch{$("telaan").checked=false}$("telaan").disabled=false};$("telaan").onchange=e=>telefoon({aan:e.target.checked});$("gastopen").onchange=e=>telefoon({open:e.target.checked});$("telkeus").onchange=e=>telefoon({adres:e.target.value});$("telnieuw").onclick=()=>{if(confirm("Oude QR-codes werken dan niet meer. Doorgaan?"))telefoon({nieuw:true})};
$("gastgroot").onclick=()=>{const c=$("gastposter"),q=$("gastqr");c.width=1000;c.height=1300;const g=c.getContext("2d");g.fillStyle="#fff";g.fillRect(0,0,1000,1300);g.fillStyle="#000";g.textAlign="center";g.font="bold 64px Segoe UI";g.fillText("Zet jouw tekst op de laser!",500,120,940);g.font="36px Segoe UI";g.fillText("Scan de code met je camera.",500,185,940);g.fillText("Je moet wel op de wifi zitten.",500,235,940);g.imageSmoothingEnabled=false;g.drawImage(q,60,290,880,880);$("gastdialoog").showModal()};
$("gastbewaar").onclick=()=>$("gastposter").toBlob(b=>{const a=document.createElement("a");a.href=URL.createObjectURL(b);a.download="Laser gasten QR.png";a.click()});
let oudeBerichten="";function toonBerichten(l){const k=JSON.stringify(l);if(k==oudeBerichten)return;oudeBerichten=k;const nieuw=l.filter(m=>m.status=="nieuw").length;$("navavond").textContent=nieuw?`Avond (${nieuw})`:"Avond";
  const knop=(t,f,h)=>{const b=document.createElement("button");b.textContent=t;if(h)b.className="hoofd";b.onclick=f;return b},doe=(id,actie)=>()=>vraag("bericht",{id,actie});$("berichten").replaceChildren(...[...l].reverse().slice(0,40).map(m=>{const d=document.createElement("div"),t=document.createElement("span"),u=document.createElement("small");d.className="avrij";t.textContent=m.tekst;t.style.flex=1;u.className="uitleg";u.textContent=`${m.naam?m.naam+", ":""}${{nieuw:"nieuw",goed:"wacht op zijn beurt",nu:"nu op de muur",getoond:"getoond"}[m.status]}`;d.append(t,u);if(m.status=="nieuw")d.append(knop("Goed",doe(m.id,"goed"),true));if(m.status=="getoond")d.append(knop("Nog een keer",doe(m.id,"goed")));if(m.status!="nu")d.append(knop("Weg",doe(m.id,"weg")));return d}));if(!l.length)$("berichten").textContent="Nog geen berichten."}
async function openAvond(){tekenAvond();try{await haalInfo();toonTelefoon(await vraag("telefoon",{}))}catch{}}
function begonAvond(){AV={...AV,...D.avond};AV.lijst=(AV.lijst||[]).filter(r=>r&&r.naam);$("avtussen").value=AV.tussen;$("avherhaal").checked=AV.herhaal;$("avberichten").checked=AV.berichten;try{const o=JSON.parse(sessionStorage.avond||"{}");if(o.loopt){AR=o;AR.gezien=false;AR.sinds=AR.fase=="show"?avNu():AR.sinds;AR.gestart=avNu()}}catch{}haalInfo().catch(()=>{})}

/* ---- voorbeeldvideo ---- */
/* Tekent een beeld zoals de laser het ongeveer laat bewegen. t: seconden sinds het begin van het blok. */
const VK={rotate:6,hflip:7,vflip:8,hmove:9,vmove:10,wave:11,size:4,zoom:5},VM={draaien:{6:150},munt:{8:190},kantelen:{7:190},zoomen:{7:170,8:170},golven:{11:120}};
function kanalenOp(s,t){if(s.soort=="figuren"){const tot=s.beelden.reduce((a,b)=>a+b[2],0);let u=t%tot,b=s.beelden[0];for(b of s.beelden){if(u<b[2])break;u-=b[2]}const k={};for(const n in b[3])if(VK[n])k[VK[n]]=b[3][n];return k}if(s.soort=="figuur")return s.draaien?{6:130+s.draaien*1.2}:{};if(s.soort=="tekst")return VM[s.beweging]||{};return s.kanalen||{}}
function tekenBewegend(c,s,t,x,y,m){const k=kanalenOp(s,t),v=n=>k[n]>=128?(k[n]-128)/127:0,TAU=2*Math.PI;c.save();let r=0;if(k[6]>=128){const l=k[6]>=192,q=(k[6]-(l?192:128))/63;r=(l?-1:1)*t*(.3+q*4)}else if(k[6])r=-k[6]/128*TAU;let sx=1,sy=1,z=1;if(v(8))sx=Math.cos(t*TAU*(.1+v(8)*.8));if(v(7))sy=Math.cos(t*TAU*(.1+v(7)*.8));if(v(7)&&v(8)&&k[7]==k[8])sy=sx;
  if(k[4]&&k[4]<=255)z=Math.max(.12,1-k[4]/235);if(k[5]>=100||v(5))z*=.75+.25*Math.cos(t*TAU*.8);else if(k[5])z*=k[5]<60?(t*.5)%1:1-(t*.5)%1;const dx=v(9)?Math.sin(t*TAU*(.05+v(9)*.3))*m*.35:0,dy=v(10)?Math.sin(t*TAU*(.05+v(10)*.3))*m*.35:0;c.translate(x+dx,y+dy);c.rotate(r);c.scale((Math.abs(sx)<.02?.02:sx)*z,(Math.abs(sy)<.02?.02:sy)*z);
  const f=fotoVan(s);if(f?.ok&&f.strook){const w=f.i.width/6;c.drawImage(f.i,Math.floor(t*4)%6*w,0,w,f.i.height,-m/2,-m/2,m,m)}else if(s.soort=="effect"&&!f?.ok){const n=s.nummer,a=s.groep=="lijnen";for(let i=0;i<9;i++){const h=(n*47+i*40+t*50)%360;c.strokeStyle=`hsl(${h} 100% 60%)`;c.lineWidth=m/220;c.beginPath();if(a)for(let q=-20;q<=20;q++)c.lineTo(q/20*m/2,Math.sin(q/3+t*(2+n%4)+i*.5)*m*.12+(i-4)*m*.045);else{const o=(i/9)*TAU+t*(.4+n%5*.15);c.arc(Math.cos(o)*m*.32,Math.sin(o*(1+n%3))*m*.26,m/90,0,TAU)}c.stroke()}}else{if(s.soort=="scroll")c.translate(m*.6-(t*m*.35)%(m*1.6),0);teken(c,s,0,0,m)}c.restore()}
let VP=null;const vpDoek=document.createElement("canvas"),vpGloed=document.createElement("canvas"),vpTot=()=>Math.max(duur(),audio?audio.duration:0);
function vpTijd(){if(!VP)return 0;return VP.speelt?Math.min(vpTot(),avNu()-VP.nul):VP.t}
function vpTeken(){if(!VP)return;const cv=$("vpbeeld"),B=cv.width,H=cv.height,c=cv.getContext("2d"),t=vpTijd(),b=blokOp(t);vpDoek.width=B;vpDoek.height=H;const q=vpDoek.getContext("2d");if(b)tekenBewegend(q,b,t-b.t,B/2,H/2,H*.86);const g=c.createRadialGradient(B/2,H/2,H*.1,B/2,H/2,H);g.addColorStop(0,"#10131a");g.addColorStop(1,"#040508");c.globalCompositeOperation="source-over";c.fillStyle=g;c.fillRect(0,0,B,H);c.globalCompositeOperation="lighter";vpGloed.width=B/4;vpGloed.height=H/4;const w=vpGloed.getContext("2d");w.filter="blur(3px) brightness(1.6)";w.drawImage(vpDoek,0,0,B/4,H/4);c.drawImage(vpGloed,0,0,B,H);c.drawImage(vpDoek,0,0);
  if(VP.speelt&&t>=(VP.eind??vpTot())-.02)vpStop();$("vptijd").textContent=`${klokTekst(t,0)} / ${klokTekst(vpTot(),0)}`;if(document.activeElement!=$("vpbalk"))$("vpbalk").value=t/vpTot()*1000}
function vpSpeel(t){maakCtx();stopGeluid();VP.speelt=true;const e=avNu()+.25+Math.max(0,vertraging());VP.nul=e-t;if(audio&&t<audio.duration)startGeluid(e,t);$("vpspeel").textContent="Pauze"}
function vpStop(){const t=vpTijd();VP.speelt=false;VP.t=t>=vpTot()-.1?0:t;VP.eind=null;stopGeluid();$("vpspeel").textContent="Afspelen";if(VP.opname){const o=VP.opname;VP.opname=null;o.stop()}}
$("vpknop").onclick=()=>{if(!S.b.length){meld("De show is nog leeg.");return}if(stand.loopt||luisterStart!=null){stopGeluid();if(stand.loopt)return meld("Er loopt al een show.",true)}VP={t:streep<vpTot()?streep:0,speelt:false,klok:elke(33,vpTeken)};$("vpstand").textContent="";$("vpdialoog").showModal();S.b.forEach(fotoVan);vpTeken()};
$("vpdialoog").addEventListener("close",()=>{if(!VP)return;VP.weg=!!VP.opname;if(VP.speelt)vpStop();VP.klok();VP=null});$("vpspeel").onclick=()=>VP.speelt?vpStop():vpSpeel(VP.t);$("vpbalk").oninput=e=>{const t=e.target.value/1000*vpTot();if(VP.opname)return;VP.speelt?vpSpeel(t):VP.t=t};
$("vpopslaan").onclick=()=>{if(VP.opname){vpStop();return}const kort=$("vpdeel").value=="30",van=kort?vpTijd():0,tot=kort?Math.min(vpTot(),van+30):vpTot(),c=maakCtx(),d=c.createMediaStreamDestination(),st=$("vpbeeld").captureStream(30),soort=["video/mp4;codecs=avc1.42E01F,mp4a.40.2","video/mp4;codecs=avc1.640028,mp4a.40.2","video/webm;codecs=vp9,opus","video/webm"].find(x=>MediaRecorder.isTypeSupported(x)),eigen=VP;bus.connect(d);d.stream.getAudioTracks().forEach(t=>st.addTrack(t));
  const o=new MediaRecorder(st,{mimeType:soort,videoBitsPerSecond:5e6,audioBitsPerSecond:192e3}),l=[];o.ondataavailable=e=>e.data.size&&l.push(e.data);o.onstop=()=>{try{bus.disconnect(d)}catch{}$("vpopslaan").textContent="Video opslaan";if(eigen.weg)return;const b=new Blob(l,{type:soort.split(";")[0]}),a=document.createElement("a");a.href=URL.createObjectURL(b);a.download=`${(S.naam||"Show").replace(/[^\p{L}\p{N} ._-]/gu,"")}.${soort.includes("mp4")?"mp4":"webm"}`;a.click();setTimeout(()=>URL.revokeObjectURL(a.href),6e4);$("vpstand").textContent=`${a.download} staat bij je downloads (${(b.size/1e6).toFixed(1)} MB).`};
  if(VP.speelt)vpStop();vpSpeel(van);VP.eind=tot;VP.opname=o;o.start(1000);$("vpopslaan").textContent="Stop de opname";$("vpstand").textContent="Opnemen duurt net zo lang als het filmpje. Laat dit venster open."};

/* ---- live muziek: geluid van de computer of de microfoon stuurt de laser ---- */
/* Bas = pulseren op de maat, midden = draaisnelheid, hoog = kleur. Het venster luistert 50 keer per seconde; de laser krijgt op de tel een nieuw rondje beelden en herhaalt dat zelf. */
let LM=null,LMwil=true,LMvast=0;const LMf={i:0,lijst:[],tel:0,laatst:0,hoek:0,links:false},LMg={bas:1,midden:1,hoog:1},LMband={bas:[30,150],midden:[250,2200],hoog:[4500,13000]};
const lmMaat=new Float32Array(500);
async function pakComputer(){if(!navigator.mediaDevices?.getDisplayMedia)throw new Error("kan niet");const s=await navigator.mediaDevices.getDisplayMedia({video:{frameRate:1},audio:{echoCancellation:false,noiseSuppression:false,autoGainControl:false,suppressLocalAudioPlayback:false},systemAudio:"include",windowAudio:"system",monitorTypeSurfaces:"include",selfBrowserSurface:"exclude"});if(!s.getAudioTracks().length){s.getTracks().forEach(t=>t.stop());throw new Error("geen geluid")}return s}
const pakMicrofoon=()=>navigator.mediaDevices.getUserMedia({audio:{echoCancellation:false,noiseSuppression:false,autoGainControl:false}});
async function startLive(){if(LM){stopLive();return}if(stand.loopt&&!stand.muziek){if(klaarVoor()>1){if(!confirm("Je show staat klaar en stopt dan. Toch doorgaan?"))return}stopGeluid();vraag("uit")}
  const knop=$("lmstart");knop.disabled=true;let stroom,bron=$("lmbron").value;try{if(bron=="computer")try{stroom=await pakComputer()}catch(e){bron="microfoon";meld(e.message=="geen geluid"?"Er kwam geen computergeluid mee. Zet bij het delen Ook systeemaudio delen aan. Ik luister nu met de microfoon.":"Computergeluid is niet gedeeld. Ik luister nu met de microfoon.")}
    if(!stroom)stroom=await pakMicrofoon()}catch(e){meld(e.name=="NotFoundError"?"Geen microfoon gevonden.":"Geen toestemming voor geluid. Klik opnieuw op Start Live Mode en sta het toe.",true);knop.disabled=false;return}
  const c=new AudioContext({latencyHint:"interactive"}),an=c.createAnalyser();an.fftSize=2048;an.smoothingTimeConstant=.35;an.minDecibels=-110;const lijn=c.createMediaStreamSource(new MediaStream(stroom.getAudioTracks()));lijn.connect(an);c.resume();
  const klok=new Worker(URL.createObjectURL(new Blob(["setInterval(()=>postMessage(0),20)"],{type:"text/javascript"})));
  LM={c,an,stroom,klok,lijn,bron,db:new Float32Array(an.frequencyBinCount),top:{bas:0,midden:0,hoog:0},nu:{bas:0,midden:0,hoog:0},traag:{bas:0,midden:0,hoog:0},vorig:0,k:Math.floor(Date.now()/20),bpm:120,nul:Date.now()/1000,zeker:0,reken:0,stil:Date.now(),stuur:0,bezig:false};lmMaat.fill(0);
  klok.onmessage=luisterLive;stroom.getAudioTracks()[0].onended=()=>{if(LM){stopLive();meld("Het delen van geluid is gestopt.")}};knop.disabled=false;LMwil=$("lmlaser").checked;LMvast=0;toonLive();if(LMwil)lmNaarLaser()}
function stopLive(){const m=LM;LM=null;if(!m)return;m.klok.terminate();m.stroom.getTracks().forEach(t=>t.stop());m.c.close();if(stand.muziek||LMvast)vraag("uit");LMvast=0;toonLive()}
function toonLive(){$("lmstart").textContent=LM?"Stop Live Mode":"Start Live Mode";$("lmstart").classList.toggle("hoofd",!LM);$("lmbron").disabled=!!LM;$("lmstatus").textContent=LM?LM.bron=="computer"?"Luistert naar het geluid van je computer":"Luistert met de microfoon":"Uit"}
/* Elke 20 ms: hoeveel bas, midden en hoog er nu is, van 0 tot 1. Hard of zacht afgespeeld maakt niet uit: de piek van de laatste tijd telt als 1. */
function luisterLive(){const m=LM;if(!m)return;const nu=Date.now(),stap=m.c.sampleRate/m.an.fftSize;m.an.getFloatFrequencyData(m.db);let totaal=0;
  for(const b in LMband){const[a,z]=LMband[b];let s=0,n=0;for(let i=Math.max(1,Math.round(a/stap));i<=z/stap&&i<m.db.length;i++,n++)s+=10**(Math.max(-120,m.db[i])/10);const v=Math.sqrt(s/Math.max(1,n));totaal=Math.max(totaal,v);m.top[b]=Math.max(v,m.top[b]*.9985,2e-4);const w=v<6e-5?0:klem(v/m.top[b]*LMg[b],0,1);m.nu[b]=w>m.nu[b]?w:m.nu[b]*.86+w*.14;m.traag[b]+=(w-m.traag[b])*(b=="bas"?.08:.04);if(b=="bas"){m.ruw=v/m.top[b];m.piek=Math.max(w,(m.piek||0)*.975)}}
  if(totaal>1.2e-4)m.stil=nu;const k=Math.floor(nu/20),op=Math.max(0,m.ruw-m.vorig);m.vorig=m.ruw;for(;m.k<k;m.k++)lmMaat[(m.k+1)%500]=0;lmMaat[k%500]=Math.max(lmMaat[k%500],op);
  if(nu-m.reken>900){m.reken=nu;zoekMaat(m,k)}
  const slag=Math.floor((nu/1000-m.nul)*m.bpm/60);if(slag!=LMf.tel){LMf.tel=slag;LMf.beurt=(LMf.beurt||0)+1;if($("lmwissel").checked&&LMf.beurt%(+$("lmtellen").value)==0)kiesLive(null)}
  if(LMvast&&nu-m.stuur>180&&!m.bezig)stuurLive(m)}
/* Zoekt het tempo en de plaats van de tel in de basslagen van de laatste 10 seconden. */
function zoekMaat(m,k){const n=500,x=new Float32Array(n);let gem=0;for(let i=0;i<n;i++){x[i]=lmMaat[(k-n+1+i+n*1e9)%n];gem+=x[i]/n}if(gem<.002){m.zeker*=.7;return}for(let i=0;i<n;i++)x[i]-=gem;
  const cor=l=>{const i=Math.floor(l),d=l-i;let s=0;for(let j=0;j+i+1<n;j++)s+=x[j]*(x[j+i]*(1-d)+x[j+i+1]*d);return s/(n-i)};const nul=cor(0)||1e-9;let best=-1,bpm=m.bpm;
  for(let t=72;t<176;t+=.5){const l=3000/t,s=(cor(l)+.6*cor(2*l)+.4*cor(3*l))/2/nul*Math.exp(-.5*(Math.log2(t/122)/.8)**2)*(m.zeker>.3&&Math.abs(t-m.bpm)<2?1.25:1);if(s>best){best=s;bpm=t}}
  m.zeker=m.zeker*.5+klem(best*2.5,0,1)*.5;if(m.zeker<.2)return;let top=-1,fase=0,fijn=bpm;for(let t=bpm-.6;t<=bpm+.6;t+=.1){const p=3000/t;for(let q=0;q<p;q++){let s=0,c=0;for(let j=n-1-q;j>1;j-=p,c++){const i=Math.round(j);s+=x[i]+.5*((x[i-1]||0)+(x[i+1]||0))}s/=c;if(s>top){top=s;fase=q;fijn=t}}}
  m.bpm=+fijn.toFixed(1);m.nul=(k-fase)*.02}
/* Computergeluid horen wij eerder dan het uit de speaker komt; de microfoon hoort het gelijk met de gasten. */
const lmLaat=m=>m.bron=="computer"?vertraging():0;
const lmStand=m=>{const stil=Date.now()-m.stil>1500;return{bas:stil?0:m.piek,midden:stil?0:m.traag.midden**.8,hoog:stil?0:m.traag.hoog}};
function beeldLive(m){const s=LMf.lijst[LMf.i],b=s.beelden[0],v=lmStand(m);return{...v,figuur:[b[0],b[1]],naam:naamVan(s),bpm:m.bpm,nul:m.nul+lmLaat(m),kleur:Math.floor((LMf.beurt||0)/2),grootte:+$("lmgrootte").value,zeker:!$("lmsnel").checked,linksom:LMf.links,golf:v.bas>.75&&LMf.i%3==0}}
async function stuurLive(m){m.stuur=Date.now();m.bezig=true;try{await fetch("/muziek_beeld",{method:"POST",headers:{"X-Sleutel":sleutel},body:JSON.stringify(beeldLive(m))})}catch{}m.bezig=false}
async function lmNaarLaser(){if(!LM)return;if(!stand.verbonden){$("lmlaser").checked=LMwil=false;meld("Er is geen laser verbonden. Je ziet het nu alleen op het scherm.");return}try{stopGeluid();await vraag("muziek_modus",beeldLive(LM));LMvast=Date.now()}catch{$("lmlaser").checked=LMwil=false}}
/* Een andere knop, Laser uit of een show neemt de laser over: dan sturen we niets meer. */
function volgLive(n){if(!LMvast)return;if(n.muziek)LMvast=1;else if(LMvast==1||Date.now()-LMvast>25000){LMvast=0;$("lmlaser").checked=LMwil=false;toonLive()}}
function kiesLive(i){const l=LMf.lijst;if(!l.length)return;if(i==null){do i=Math.floor(Math.random()*l.length);while(l.length>1&&i==LMf.i)}if(i!=LMf.i)LMf.links=!LMf.links;LMf.i=i;[...$("lmraster").children].forEach((b,j)=>b.classList.toggle("aan",j==i))}
function vulLiveMuziek(){if(!LMf.lijst.length){const al=new Set;LMf.lijst=D.paginas.Feest.filter(s=>{if(s.soort!="figuren")return false;const b=s.beelden[0],k=b[0]+b[1];if(!["lines","arcs","bright_dots"].includes(b[0])||al.has(k))return false;al.add(k);return true})}
  $("lmraster").replaceChildren(...LMf.lijst.map((s,i)=>vak(s,()=>kiesLive(i))));kiesLive(LMf.i);toonLive()}
$("lmstart").onclick=startLive;$("lmlaser").onchange=e=>{LMwil=e.target.checked;if(!LM)return;if(LMwil)lmNaarLaser();else{LMvast=0;vraag("uit")}};
for(const b in LMg){const e=$("lm"+b);try{e.value=localStorage["lm"+b]??100}catch{}LMg[b]=e.value/100;e.oninput=()=>{LMg[b]=e.value/100;try{localStorage["lm"+b]=e.value}catch{}}}
/* Voorbeeld op het scherm: hetzelfde figuur, 60 keer per seconde. */
const lmDoek=document.createElement("canvas");let lmTijd=0;
function tekenLive(){const cv=$("lmbeeld");if(tab!="livemuziek"||!cv.clientWidth)return;const[c,b,h]=vlak(cv),m=LM,nu=performance.now(),dt=Math.min(.1,(nu-lmTijd)/1000);lmTijd=nu;c.fillStyle="#000";c.fillRect(0,0,b,h);const s=LMf.lijst[LMf.i];if(!s)return;
  const v=m?lmStand(m):{bas:0,midden:0,hoog:0},puls=m?m.nu.bas:0;
  if(m){const n=64,bw=b/n;for(let i=0;i<n;i++){const j=Math.floor(2*(m.db.length*.55/2)**(i/n)),d=klem((m.db[j]+95)/75,0,1);c.fillStyle=`hsl(${190+i*2.4} 70% ${18+d*16}%)`;c.fillRect(i*bw+1,h-d*h*.4,bw-2,d*h*.4)}}
  LMf.hoek+=(LMf.links?-1:1)*dt*(m?.15+v.midden*3.2:.1);const maat=Math.min(b,h)*.86*(+$("lmgrootte").value/100)*(m?.62+.38*puls:.75),f=fotoVan(s);if(f?.ok){const D2=600;lmDoek.width=lmDoek.height=D2;const q=lmDoek.getContext("2d"),tint=v.hoog>.45?null:["#5a7dff","#d05bff","#49e08a","#ffffff","#ff5252"][Math.floor((LMf.beurt||0)/2)%(v.hoog<.2?2:5)];q.fillStyle="#000";q.fillRect(0,0,D2,D2);q.filter=tint?"grayscale(1) brightness(2.2)":`saturate(1.6) brightness(1.4) hue-rotate(${Math.round(nu*v.hoog*.12)%360}deg)`;const g=f.i.width/f.i.height,w=g>1?D2:D2*g;q.drawImage(f.i,(D2-w)/2,(D2-w/g)/2,w,w/g);q.filter="none";if(tint){q.globalCompositeOperation="multiply";q.fillStyle=tint;q.fillRect(0,0,D2,D2)}
    c.save();c.globalCompositeOperation="lighter";c.translate(b/2,h/2);c.rotate(LMf.hoek);c.drawImage(lmDoek,-maat/2,-maat/2,maat,maat);c.restore()}
  for(const k in LMband){const e=$("lmm"+k);e.style.transform=`scaleX(${m?m.nu[k].toFixed(3):0})`}
  const op=m?((Date.now()/1000-m.nul-lmLaat(m)+60)*m.bpm/60)%1:1;$("lmtel").style.background=m&&m.zeker>.2&&op<.2?KLEUR.groen:"#444";$("lmbpm").textContent=m?Date.now()-m.stil>1500?"Stil":m.zeker>.2?`${m.bpm.toFixed(0)} BPM`:"Maat zoeken...":"";}

/* ---- toetsen ---- */
addEventListener("keydown",e=>{const typt=/^(INPUT|TEXTAREA|SELECT)$/.test(e.target.tagName)&&!["range","checkbox"].includes(e.target.type);if(e.ctrlKey&&e.key.toLowerCase()=="s"){e.preventDefault();if(tab=="show"&&!document.querySelector("dialog[open]")&&!e.repeat)slaOp(e.shiftKey?null:S.naam);return}if($("tekortdialoog").open||$("nuldialoog").open||$("showdialog").open||$("muziekdialoog").open||$("speakerdialoog").open||$("vpdialoog").open||$("gastdialoog").open){if(e.key=="Escape"){stopGeluid();vraag("uit")}return}if($("naamdialoog").open)return;if($("songdialoog").open){if(e.key=="Escape"){stopGeluid();vraag("uit")}if(tikregels){if(e.key==" "||e.key=="Enter"){if(!e.repeat)tikRegel();e.preventDefault()}else if(e.key=="Backspace"){tikTerug();e.preventDefault()}}return}if($("camdialoog").open){if(e.key=="Escape"){camloopt=false;vraag("uit")}return}
  if(e.key=="Escape"){stopGeluid();vraag("uit");e.preventDefault();return}
  if(tab=="tekst"&&e.ctrlKey&&e.key=="Enter"){toonTekst(false);return}if(typt)return;if(e.target.type=="range"&&e.key.startsWith("Arrow"))return;
  if(meting)return;if(e.ctrlKey&&e.key.toLowerCase()=="z"){if(tab=="tekenen")e.shiftKey?volgende():vorige();if(tab=="show")herstelShow(e.shiftKey);e.preventDefault();return}if(e.ctrlKey&&tab=="show"&&!e.altKey){const f={x:knipUit,c:kopieer,v:()=>plak(),d:dupliceer,y:()=>herstelShow(true),a:()=>{gekozen=new Set(S.b);toonBlok()}}[e.key.toLowerCase()];if(f){f();e.preventDefault()}return}if(e.ctrlKey&&tab=="tekenen"&&/^[yd]$/i.test(e.key)){e.key.toLowerCase()=="y"?volgende():dubbel();e.preventDefault();return}if(e.ctrlKey||e.altKey||e.metaKey)return;
  if(e.key=="Backspace"&&tab!="show"&&tab!="tekenen"){vraag("donker");e.preventDefault();return}
  if(tab=="live"){const p={ArrowLeft:-1,ArrowRight:1,ArrowUp:-10,ArrowDown:10}[e.key];
    if(e.target.tagName=="BUTTON"&&!e.target.classList.contains("vak")&&(e.key==" "||e.key=="Enter"))return;
    if(p){loop(p);e.preventDefault()}else if(e.key==" "||e.key=="Enter"){if(!e.repeat)vuur(Math.max(0,actief));e.preventDefault()}else if(e.key=="-"){if(!e.repeat)tik()}
    else if(e.key=="PageDown"||e.key=="PageUp"){const p=paginas();pagina=p[(p.indexOf(pagina)+(e.key=="PageDown"?1:p.length-1))%p.length];actief=-1;vulLive();e.preventDefault()}else{const i=TOETS.indexOf(e.key.toLowerCase());if(e.key.length==1&&i>=0&&!e.repeat)vuur(i)}}
  if(tab=="tekenen"){if(e.key=="Enter"){if(e.target.tagName!="BUTTON"||e.target.id=="toontekening")toonTekening(),e.preventDefault()}else if(e.key=="Delete"||e.key=="Backspace"){vw[kies]?voorwerpWeg():e.key=="Backspace"&&vorige();e.preventDefault()}
    else if(e.key.startsWith("Arrow")&&vw[kies]){const s=e.shiftKey?30:8;onthoud();schuif(vw[kies],e.key=="ArrowLeft"?-s:e.key=="ArrowRight"?s:0,e.key=="ArrowUp"?s:e.key=="ArrowDown"?-s:0);tekenVlak();e.preventDefault()}}
  if(tab=="show"){if(e.key==" "){lopend()!=null?$("stop").click():speel();e.preventDefault()}if((e.key=="Delete"||e.key=="Backspace")&&gekozen.size){wisBlokken();e.preventDefault()}else if((e.key=="Delete"||e.key=="Backspace")&&strook){strookWeg(strook);e.preventDefault()}if(e.key=="ArrowLeft"||e.key=="ArrowRight"){zetStreep(streep+(e.key=="ArrowLeft"?-1:1)*(e.shiftKey?5:1));zorgZichtbaar(streep);e.preventDefault()}}});

/* ---- stand volgen ---- */
let weg=0;$("via").onchange=e=>vraag("via_computer",{aan:e.target.checked}).then(()=>actief>=0&&vuur(actief));async function volg(){try{const bij=startNr,r=await fetch("/stand?v=@@VENSTER@@",{headers:{"X-Sleutel":sleutel}});const n=await r.json();weg=0;if(bij!=startNr){straks(50,volg);return} /* dit antwoord is van voor de start */const liep=stand.show;if(liep&&!n.show&&!losseShow){stopGeluid();streep=0}if(!n.show)losseShow=false;if(n.show&&liep?.klaar&&liep.nul==n.show.nul)n.show.klaar=true;stand=n;toonLaser(n);if(n.bezoek!=oudBezoek){oudBezoek=n.bezoek;telStatus()}toonBerichten(n.berichten||[]);(n.opdrachten||[]).forEach(telefoonDoet);avTik();$("standtekst").textContent=n.tekst||"Klaar";$("standtekst").title=n.tekst;$("lampje").className=n.soort=="fout"?"fout":n.soort=="bezig"?"bezig":n.aan?"aan":"";
    if(n.formaat&&Date.now()>formaatVast)toonFormaat(n.formaat);
    const w=n.show&&n.show.begin-Date.now()/1000;$("klaartekst").textContent=w>10?`Begint over ${w>3600?Math.floor(w/3600)+" uur en ":""}${Math.floor(w%3600/60)} min ${Math.floor(w%60)} sec.`:""}
  catch{if(++weg==5&&!klaar){$("standtekst").textContent="Geen contact met het programma. Start het opnieuw.";$("lampje").className="fout"}}straks(300,volg)}
let vorig=null;function lus(){tekenLive();const t=lopend();if(t!=null&&tab=="show"){const x=t*zoom;if(!sleep&&(x<vakel.scrollLeft||x>vakel.scrollLeft+vakel.clientWidth-40))vakel.scrollLeft=x-60;tekenLijn();tekenVoorbeeld()}else if(vorig!=null&&tab=="show"){tekenLijn();tekenVoorbeeld()}vorig=t;
  const f=((Date.now()/1000-maatnul)*(+$("bpm").value||120)/60)%1;$("maatlamp").style.background=f<.2?KLEUR.groen:"#444";requestAnimationFrame(lus)}
document.addEventListener("change",e=>{if(e.target.type=="range"||e.target.type=="checkbox")e.target.blur()});
addEventListener("resize",()=>{tekenVlak();tekenPad();maakLengte();hertekenStraks()});
(async()=>{D=await vraag("start");taal(D.taal,false);S=D.show;S.b=uitStappen(S.stappen);L=D.live;kleurknoppen($("livekleur"),["eigen",...D.kleuren],L.kleur,k=>{L.kleur=k;liveAnders()});kleurknoppen($("tekstkleur"),[...D.kleuren,"regenboog"],"geel",()=>{for(const k in kaarten)delete kaarten[k].kleur;tekstAnders()});kleurknoppen($("penkleur"),D.kleuren,"groen",k=>{if(vw[kies]){onthoud();vw[kies].forEach(l=>l[0]=KNR[k]);tekenVlak()}if(pal=="lucide")vulPalet()});
  kleurknoppen($("kaartkleur"),D.kleuren,"geel",k=>kaartAnders({kleur:k}));for(const i of["tekstbeweging","tekenbeweging","kaartbeweging","blokbeweging"])$(i).replaceChildren(...D.bewegingen.map(n=>{const o=document.createElement("option");o.value=n;o.textContent=n;return o}));
  $("overgangtest").onclick=()=>{stopGeluid();vraag("overgangtest")};const og=n=>$("overgang").replaceChildren(...[1,2,3].map(i=>{const b=document.createElement("button");b.textContent=i;b.classList.toggle("aan",i==n);b.onclick=async()=>{await vraag("overgang",{manier:i});og(i);meld(`Vanaf nu gebruikt het programma manier ${i}.`)};return b}));og(D.overgang);kleurknoppen($("songkleur"),D.kleuren,"wit");kleurknoppen($("blokkleur"),D.kleuren,null,k=>{const vast=[...gekozen].filter(b=>b.beelden).length;wijzig(()=>gekozen.forEach(b=>kleurBlok(b,k)));if(vast&&!(k in FK))meld("Ingebouwde figuren kennen alleen wit, rood, groen, blauw en paars.")});zetLive();vulLive();vulPalet();toonRij();vulShows();tekstAnders();toonBlok();ga("instellen");controleStraks();haalLucide().catch(()=>{});begonAvond();volg();await haalMuziek();lus()})();
</script></body></html>
'''


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        tell(f"Laser Control could not start / kon niet starten:\n\n{type(error).__name__}: {error}")
        raise
