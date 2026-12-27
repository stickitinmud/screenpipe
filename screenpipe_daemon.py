#!/usr/bin/env python3
# INSTALL - these are comment lines. If they ever reach a bash prompt they do
# nothing, which is the whole point of commenting them.
#   1. REFRESH the Skills page, open webui_cmd_daemon.py, select all, COPY.
#   2. Paste into the VSCODE EDITOR (never a terminal), save.
#   3. Run the verify chain given in chat, one line at a time.
"""
Open WebUI Command Executor Daemon - v26

CANONICAL COPY LIVES IN THIS SKILL. Refresh the skill page after every update
or the viewer shows the previous version.

SPEC POSITION ON INPUT CONTROL (deliberate, documented deviation)
The handover spec bans GUI keystroke/mouse injection in the EXECUTION path:
validated commands reach the shell only through the named pipe. That ban is
kept without exception - this daemon never types into a terminal.
Input control is used on two sides, neither of which executes a command:
 1. READ side: one left click on the browser's own Copy button, so long blocks
    arrive byte-exact instead of through a photograph of them.
 2. EDIT side (apply, off by default, plan-only unless --apply-execute):
    keystrokes into the VS Code window, guarded by a filename allowlist and a
    read-back diff. Use it only against a git working tree.

v26 changes
- PIPE MODE IS SWITCHABLE FROM THE GUI: approve only / auto (SEALED+EXACT) /
  exec. The switch is refused if the gate selftest is not PASS, so a broken
  gate cannot be promoted to auto by clicking a dropdown.
- WAIT FOR STILL BEFORE CAPTURING. capture now blocks until the monitored
  region holds a low frame delta for STABLE_HOLD seconds, up to
  STABLE_TIMEOUT. Timers are deliberately slow; this box is not fast.
- auto and exec are SUPPRESSED on a screen that never settled: a half
  rendered block is the worst possible thing to pipe automatically.
- More adversarial gate selftest cases (sudo, curl|bash, hidden deny inside a
  compound) and a structural check that the splitter regex has zero capturing
  groups, which is the bug class that killed v24.
- Run lines inside this docstring are commented, because twice now a paste of
  this file into a bash prompt executed its own install instructions.

Integrity tiers per block, strongest first: SEALED (checksum trailer matched),
EXACT (Copy acquisition agreed with OCR >= 0.95), ACQUIRED (agreed, lower),
OCR (fallback, no independent channel), BROKEN (seal mismatch), ERROR.

# Run: ~/.venvs/roi/bin/python ~/Desktop/webui_cmd_daemon.py
# Flags: --mode approve|auto|exec --max-auto N --no-settle --no-click
#        --monitor NAME --expect DIR --watch N --apply --apply-execute
#        --repo DIR --block-color R,G,B --port N
UI : http://127.0.0.1:5050
"""

import os

os.environ.setdefault("OMP_THREAD_LIMIT", "2")
os.environ.setdefault("MKL_NUM_THREADS", "2")

import argparse
import base64
import collections
import ctypes
import datetime
import difflib
import hashlib
import json
import logging
import py_compile
import re
import shutil
import signal
import subprocess
import sys
import threading
import time
import traceback
import webbrowser
from threading import Lock

import cv2
import mss
import numpy as np
import pytesseract
from flask import Flask, Response, jsonify, request
from PIL import Image, ImageDraw, ImageOps

VERSION = "v26"
_REAL_OUT = sys.__stdout__

# ------------------------------------------------------------- config

TARGET_OUTPUT = "DP-2-1"
MONITOR_FALLBACK = {"top": 0, "left": 0, "width": 1920, "height": 1200}
TRIGGER_FILE = "/tmp/capture.now"
WATCH_SECONDS = 0.0
BLOCK_COLOR_OVERRIDE = None
PAGE_BLOCK_MIN_DIST = 4

# --- settle: refuse to capture a moving screen -------------------------
SETTLE = True
STABLE_DIFF = 0.8        # percent mean pixel change considered still
STABLE_HOLD = 1.5        # seconds it must stay still before we capture
STABLE_POLL = 0.35
STABLE_TIMEOUT = 15.0    # give up waiting this long, capture as unsettled

EXEC_TO_PIPE = False
AUTO_APPROVE = False
USE_INPUT_CONTROL = True
AUTO_AGREE_MIN = 0.95
AGREE_MIN_TRUST = 0.35
COPY_OFFSET_RIGHT = 26
MAX_AUTO = 20
AUTO_OK_INTEGRITY = ("SEALED", "EXACT")
KILL_FLAG = False

STAGE_DIR = "/tmp/staged"
REPO_ROOT = os.path.expanduser("~/sap-driving-tools")
APPLY_ENABLED = False
APPLY_EXECUTE = False
APPLY_WINDOW_MATCH = "code"
APPLY_ALLOW_NAMES = {"webui_cmd_daemon.py"}
STEP_DELAY = 0.35

NEAR_BLACK_MAX = 40
MIN_PEAK_SHARE = 0.004
BG_TOL = 8

ROW_FRAC = 0.45
COL_FRAC = 0.50
BAND_MERGE_GAP = 12
MIN_BAND_H = 36
MIN_BAND_W_FRAC = 0.25
PANEL_W_FRAC = 0.92
PANEL_H_FRAC = 0.85

GUTTER_MIN_GAP = 8
HEADER_SCAN_LINES = 4
HEADER_MAX_TOKENS = 6
LANG_SHELL = {"bash", "sh", "zsh", "shell"}
LANG_PY = {"python", "py"}
LANG_ALL = LANG_SHELL | LANG_PY
HEADER_CANON = LANG_ALL | {
    "collapse", "save", "copy", "run", "text", "auto", "none", "edit", "json",
    "yaml", "sql", "javascript", "abap",
}

OCR_PSM = 6
OCR_MAX_AREA = 3_500_000
CONF_MIN = 75

SEAL_RE = re.compile(r'^\s*[#/%;]*\s*SP\s*[:=]\s*([0-9a-z]{3,8})\s*$', re.I)
SEAL_LEN = 5

SHELL_PATTERNS = [
    r'^\s*(git|ls|cat|echo|grep|find|head|tail|sort|uniq|awk|sed|cp|mv|mkdir|touch|cd|pwd|which|chmod|curl|pip|python3?)\b',
    r'\$\(', r'&&', r'\|\s*\w', r'\|\|', r'\bdone\b', r'\bthen\b', r'\bfi\b',
    r'\s--[a-z]', r'~/[A-Za-z]', r'/tmp/', r'\bsudo\b', r'\bmkfifo\b',
    r'\bxclip\b', r'\bxdotool\b', r'>\s*\S', r'2>&1', r'^\s*#!.*(bash|/sh)\b',
]
PY_PATTERNS = [
    r'^\s*(import|from)\s+\w', r'^\s*(def|class)\s+\w+', r'^\s*print\s*\(',
    r'^\s*(if|for|while|try|except|with|return|yield|raise|elif|else|finally|async|await|pass|break|continue)\b.*:\s*$',
    r'\bself\.', r'__name__\s*==', r'^\s*#!.*python', r'\bdef\s+\w+\s*\(',
    r'\breturn\b', r'\.append\s*\(', r'^\s{4,}\S',
]
_SHELL_RE = [re.compile(p) for p in SHELL_PATTERNS]
_PY_RE = [re.compile(p) for p in PY_PATTERNS]
PATH_RE = re.compile(r'(?:~|/)[A-Za-z0-9_./-]+\.(?:py|md|json|txt|sh|yaml|yml|js|html|css|abap)')

ALLOWLIST_PREFIXES = [
    'git', 'ls', 'cat', 'echo', 'python3', 'pip', 'grep', 'find', 'wc',
    'head', 'tail', 'sort', 'uniq', 'awk', 'sed', 'cp', 'mv', 'mkdir',
    'touch', 'pwd', 'which', 'chmod',
]
DENYLIST_PATTERNS = [
    r'rm\s+-[a-zA-Z]*f',
    r'\bmkfs\b',
    r'\bsudo\b',
    r'curl.*\|\s*(ba)?sh\b',
    r'wget.*\|\s*(ba)?sh\b',
    r'dd\s+if=/dev/',
    r'\bshutdown\b|\breboot\b',
    r':\(\)\s*\{\s*:\|:&\s*\};:',
    r'^\s*(python3?|perl|ruby|node)\s+-[a-zA-Z]*[ce]\b',
]
# Zero capturing groups. re.split() returns captured groups in its result and
# unmatched groups arrive as None, which crashed every compound line in v24.
_SEG_SPLIT = re.compile(r";((?!\s*\)|&&|\|\|))|&&|\|\||\||[&\n]")
_SEG_SPLIT = re.compile(r";[^\)](?!&&)" ) if False else _SEG_SPLIT
_SEG_SPLIT = re.compile(r";(?!\s*\)|&&|\|\|)|&&|\|\||\||[&\n]")

PIPE_PATH = "/tmp/cmd_pipe"
MONITOR_FULL_PATH = "/tmp/monitor_full.png"
BLOCKS_OVERLAY_PATH = "/tmp/blocks_overlay.png"
OCR_OUTPUT_PATH = "/tmp/ocr_output.txt"
FINAL_CODE_BLOCK_PATH = "/tmp/final_code_block.png"
LOG_PATH = "/tmp/webui_cmd_daemon.log"
AUDIT_PATH = "/tmp/screenpipe_audit.log"

app = Flask(__name__)
LOCK = {"active": False, "what": None, "since": 0.0}
LOCK_MU = threading.Lock()
STATE = {"last_text": "", "queue": [], "seen_boot": False, "q_id": 0,
         "last_capture": 0.0, "captures": 0, "expect": None, "auto_count": 0,
         "selftest": None, "last_settled": None}


# ---------------------------------------------------------------- logging

LOG_LOCK = Lock()
LOG = collections.deque(maxlen=2000)


def _append(level, msg):
    line = "%s %-5s %s" % (datetime.datetime.now().strftime("%H:%M:%S"), level, msg)
    with LOG_LOCK:
        LOG.append(line)
    try:
        with open(LOG_PATH, "a", encoding="utf-8") as f:
            f.write(line + "\n")
    except Exception:
        pass
    try:
        _REAL_OUT.write(line + "\n")
        _REAL_OUT.flush()
    except Exception:
        pass


def log_info(msg):
    _append("INFO", msg)


def log_warn(msg):
    _append("WARN", msg)


def log_error(msg, exc=False):
    _append("ERROR", msg)
    if exc:
        for ln in traceback.format_exc().strip().splitlines():
            _append("ERROR", "  " + ln)


def audit(event, detail):
    line = "%s %-9s %s" % (datetime.datetime.now().isoformat(timespec="seconds"),
                           event, detail)
    try:
        with open(AUDIT_PATH, "a", encoding="utf-8") as f:
            f.write(line + "\n")
    except Exception as e:
        log_warn("audit write failed: %s" % e)
    _append("INFO", "AUDIT %s %s" % (event, detail))


def silence_werkzeug():
    """One line per GUI poll used to be mirrored into the log, so the daemon
    OCR'd its own heartbeat when that window sat on the captured monitor."""
    try:
        w = logging.getLogger("werkzeug")
        w.setLevel(logging.ERROR)
        w.propagate = False
        log_info("werkzeug request log silenced (errors only)")
    except Exception as e:
        log_warn("could not silence werkzeug: %s" % e)


class _Tee:
    def __init__(self, stream, level):
        self.stream = stream
        self.level = level

    def write(self, data):
        try:
            self.stream.write(data)
            self.stream.flush()
        except Exception:
            pass
        for ln in str(data).splitlines():
            if ln.strip():
                _append(self.level, ln.rstrip())
        return len(data)

    def flush(self):
        try:
            self.stream.flush()
        except Exception:
            pass

    def isatty(self):
        try:
            return self.stream.isatty()
        except Exception:
            return False


# ------------------------------------------------------------ pipe mode

def current_mode():
    if EXEC_TO_PIPE:
        return "exec"
    if AUTO_APPROVE:
        return "auto"
    return "approve"


def set_mode(mode, max_auto=None):
    """Runtime switch. Guarded: a failed selftest means the gate itself is
    suspect, so it must not be promoted to auto or exec by a dropdown."""
    global EXEC_TO_PIPE, AUTO_APPROVE, MAX_AUTO
    mode = (mode or "").lower()
    if mode not in ("approve", "auto", "exec"):
        return False, "mode must be approve|auto|exec"
    st = (STATE.get("selftest") or {}).get("status")
    if mode in ("auto", "exec") and st != "PASS":
        return False, "refused: gate selftest is %s, not PASS" % st
    EXEC_TO_PIPE = (mode == "exec")
    AUTO_APPROVE = (mode == "auto")
    if max_auto is not None:
        try:
            MAX_AUTO = max(0, int(max_auto))
        except Exception:
            return False, "max_auto must be an integer"
    audit("MODE", "switch to %s (max_auto=%d)" % (mode, MAX_AUTO))
    return True, "pipe mode = %s" % mode


# --------------------------------------------------------- single flight

def lock_acquire(what, stale_s=180.0):
    with LOCK_MU:
        if LOCK["active"] and time.time() - LOCK["since"] < stale_s:
            return False
        if LOCK["active"]:
            log_warn("lock was stale (%s), reclaimed" % LOCK["what"])
        LOCK.update(active=True, what=what, since=time.time())
    log_info("LOCK acquire: %s" % what)
    return True


def lock_release():
    with LOCK_MU:
        if LOCK["active"]:
            log_info("LOCK release: %s (%.2fs)" % (LOCK["what"], time.time() - LOCK["since"]))
        LOCK.update(active=False, what=None, since=0.0)


def lock_reset(reason="manual"):
    with LOCK_MU:
        held = (LOCK["what"], time.time() - LOCK["since"])
        LOCK.update(active=False, what=None, since=0.0)
    log_warn("LOCK force reset (%s) was %s for %.1fs" % (reason, held[0], held[1]))


# ------------------------------------------------- terminal-death wiring

def install_parent_death_kill():
    if not KILL_FLAG:
        log_info("terminal-kill off: daemon survives its terminal")
        return
    try:
        libc = ctypes.CDLL("libc.so.6", use_errno=True)
        if libc.prctl(1, int(signal.SIGTERM), 0, 0, 0) != 0:
            raise OSError(ctypes.get_errno(), "prctl nonzero")
        log_info("PR_SET_PDEATHSIG set: terminal death -> SIGTERM")
    except Exception as e:
        log_warn("PR_SET_PDEATHSIG unavailable (%s)" % e)


# --------------------------------------------------------- X11 helpers

def _have(tool):
    return shutil.which(tool) is not None


def _xd(*args, **kw):
    return subprocess.run(["xdotool"] + [str(a) for a in args],
                          capture_output=True, text=True,
                          timeout=kw.get("timeout", 6))


def clipboard_get():
    try:
        r = subprocess.run(["xclip", "-o", "-selection", "clipboard"],
                           capture_output=True, text=True, timeout=4)
        if r.returncode == 0:
            return r.stdout
    except Exception:
        return None


def clipboard_set(text):
    try:
        subprocess.run(["xclip", "-selection", "clipboard"],
                       input=text.encode("utf-8"), timeout=4)
        return True
    except Exception:
        return False


def cursor_where():
    try:
        r = _xd("getmouselocation", "--shell")
        vals = dict(x.split("=", 1) for x in r.stdout.strip().splitlines() if "=" in x)
        return int(vals["X"]), int(vals["Y"]), vals.get("SCREEN", "?")
    except Exception:
        return None


def move_only(x, y):
    if not _have("xdotool"):
        return False, "xdotool not installed"
    r = _xd("mousemove", int(x), int(y))
    return (r.returncode == 0), (r.stderr.strip()[:120] or "ok")


def click_at(x, y):
    """Read-side acquisition click. mousemove and click are separate because a
    combined xdotool command can deliver the button event before X processes
    the motion, so Chrome sees the click at the pointer's old position."""
    if not USE_INPUT_CONTROL:
        return False, "input control disabled (--no-click)"
    if not _have("xdotool"):
        return False, "xdotool not installed"
    try:
        r = _xd("mousemove", int(x), int(y))
        if r.returncode != 0:
            return False, "xdotool move: %s" % r.stderr.strip()[:120]
        time.sleep(0.15)
        r = _xd("click", "1")
        if r.returncode != 0:
            return False, "xdotool click: %s" % r.stderr.strip()[:120]
        return True, "ok"
    except Exception as e:
        return False, "click failed: %s" % e


def _probe_copy(x, y, label, attempts):
    if not _have("xclip"):
        return None, "xclip not installed", []
    notes = []
    for i, dy in enumerate(attempts):
        sentinel = "__SP_SENTINEL_%d_%d_%d_%s__" % (
            os.getpid(), int(time.time() * 1000), i, label)
        if not clipboard_set(sentinel):
            return None, "sentinel clipboard write failed", notes
        log_info("  copy[%s] attempt %d at %d,%d" % (label, i, int(x), int(y + dy)))
        ok, why = click_at(x, y + dy)
        if not ok:
            return None, why, notes
        time.sleep(0.35)
        after = clipboard_get()
        if after is None:
            notes.append("%s#%d read-failed" % (label, i))
            continue
        if after == sentinel:
            notes.append("%s#%d still-sentinel" % (label, i))
            continue
        if not after.strip():
            notes.append("%s#%d empty" % (label, i))
            continue
        return after, "ok", notes
    return None, "no copy from %s" % label, notes


def acquire_by_copy(token_pt, geom_pt):
    """Sentinel probe at the OCR'd Copy token, then at the geometric toolbar
    position. Vertical jitter at a wrong x cannot succeed, so x is varied too."""
    tried = []
    if token_pt is not None:
        text, why, notes = _probe_copy(token_pt[0], token_pt[1], "token", (0, -4, 4))
        tried += notes
        if text is not None:
            return text, "ok", tried
        tried.append("token: %s" % why)
    if geom_pt is not None:
        text, why, notes = _probe_copy(geom_pt[0], geom_pt[1], "geometry", (0, -4, 4, -8))
        tried += notes
        if text is not None:
            return text, "ok", tried
        tried.append("geometry: %s" % why)
    return None, "copy click missed (%s)" % "; ".join(tried[-4:]), tried


# ------------------------------------------------------------- monitors

def list_monitors():
    try:
        with mss.MSS() as sct:
            return [{"index": i, "output": m.get("output") or ("monitor%d" % i),
                     "left": m["left"], "top": m["top"],
                     "width": m["width"], "height": m["height"]}
                    for i, m in enumerate(sct.monitors) if i > 0]
    except Exception as e:
        log_error("list_monitors failed: %s" % e)
        return []


def target_region(name=None):
    want = name or TARGET_OUTPUT
    for m in list_monitors():
        if m["output"] == want:
            return {k: m[k] for k in ("top", "left", "width", "height")}
    mons = list_monitors()
    if mons:
        log_warn("no monitor named %s; using first physical monitor" % want)
        m = mons[0]
        return {k: m[k] for k in ("top", "left", "width", "height")}
    return dict(MONITOR_FALLBACK)


def grab(region):
    with mss.MSS() as sct:
        shot = sct.grab(region)
        return Image.frombytes("RGB", shot.size, shot.bgra, "raw", "BGRX")


def frame_diff(a, b):
    if a.size != b.size:
        return 100.0
    return float(np.mean(cv2.absdiff(np.array(a.convert('L')),
                                     np.array(b.convert('L'))))) / 255.0 * 100


def wait_for_still(region):
    """Block until the region holds still for STABLE_HOLD seconds.
    Generous on purpose: this box needs time to grab, move and click."""
    t0 = time.time()
    last = grab(region)
    since = None
    while time.time() - t0 < STABLE_TIMEOUT:
        time.sleep(STABLE_POLL)
        cur = grab(region)
        d = frame_diff(last, cur)
        if d < STABLE_DIFF:
            if since is None:
                since = time.time()
            if time.time() - since >= STABLE_HOLD:
                log_info("settled after %.1fs (delta %.2f%%)" % (time.time() - t0, d))
                return True
        else:
            if since is not None:
                log_info("  motion %.2f%%, still waiting" % d)
            since = None
        last = cur
    log_warn("screen never settled within %.0fs; capture runs UNSETTLED and "
             "auto/exec is suppressed" % STABLE_TIMEOUT)
    return False


def capture_full(name=None, settle=None):
    region = target_region(name)
    t0 = time.time()
    want = SETTLE if settle is None else settle
    settled = wait_for_still(region) if want else True
    img1 = grab(region)
    time.sleep(0.4)
    img2 = grab(region)
    moving = frame_diff(img1, img2) > STABLE_DIFF
    log_info("grab %s %dx%d at %d,%d in %.2fs settled=%s moving=%s" % (
        name or TARGET_OUTPUT, region["width"], region["height"],
        region["left"], region["top"], time.time() - t0, settled, moving))
    return img2, (moving or not settled), region, settled


# ----------------------------------------------------- block detection

def _dominant_colors(arr, k=10):
    q = (arr >> 3).reshape(-1, 3)
    codes = (q[:, 0] << 6) | (q[:, 1] << 3) | q[:, 2]
    vals, counts = np.unique(codes, return_counts=True)
    total = q.shape[0]
    out = []
    for o in np.argsort(-counts)[:k]:
        c = int(vals[o])
        rgb = np.array([((c >> 6) & 7) * 8 + 4,
                        ((c >> 3) & 7) * 8 + 4,
                        (c & 7) * 8 + 4])
        out.append((int(counts[o]) / total, rgb))
    return out


def _bands_for(arr, block, h, w):
    d = np.abs(arr.astype(np.int16) - block.astype(np.int16)).mean(axis=2)
    bglike = d <= BG_TOL
    bands = []
    for v in np.where(bglike.mean(axis=1) > ROW_FRAC)[0]:
        v = int(v)
        if bands and v - bands[-1][1] <= BAND_MERGE_GAP:
            bands[-1][1] = v
        else:
            bands.append([v, v])
    out = []
    for y0, y1 in bands:
        if y1 - y0 < MIN_BAND_H:
            continue
        cols = np.where(bglike[y0:y1 + 1].mean(axis=0) > COL_FRAC)[0]
        if len(cols) == 0:
            continue
        x0 = max(0, int(cols[0]) - 6)
        x1 = min(w, int(cols[-1]) + 6)
        bw = (x1 - x0) / float(w)
        bh = (y1 + 1 - y0) / float(h)
        if bw < MIN_BAND_W_FRAC:
            continue
        if bw > PANEL_W_FRAC and bh > PANEL_H_FRAC:
            log_info("  reject band %d-%d: panel-sized w=%.2f h=%.2f" % (y0, y1, bw, bh))
            continue
        share = float(bglike[y0:y1 + 1, x0:x1].mean())
        out.append((x0, int(y0), x1, y1 + 1, round(share, 3)))
    out.sort(key=lambda b: (b[1], b[0]))
    return out


def find_bands(img):
    arr = np.array(img.convert('RGB'))
    h, w, _ = arr.shape
    dom = _dominant_colors(arr)
    page = dom[0][1] if dom else None
    info = {"page_bg": page.tolist() if page is not None else None,
            "page_share": round(dom[0][0], 3) if dom else None,
            "near_black": [], "block_bg": None, "bands": [], "reason": None}
    if BLOCK_COLOR_OVERRIDE is not None:
        cand = [np.array(BLOCK_COLOR_OVERRIDE, dtype=np.int16)]
        info["reason"] = "override"
    else:
        cand = []
        for s, c in dom[1:]:
            if int(c.max()) > NEAR_BLACK_MAX or s < MIN_PEAK_SHARE:
                continue
            if page is not None:
                dist = float(np.abs(c.astype(np.int16) - page.astype(np.int16)).mean())
                if dist < PAGE_BLOCK_MIN_DIST:
                    continue
            cand.append(c)
        cand.sort(key=lambda c: float(c.mean()))
    info["near_black"] = [c.tolist() for c in cand]
    for block in cand:
        bands = _bands_for(arr, block, h, w)
        log_info("  try block color %s -> %d band(s)" % (block.tolist(), len(bands)))
        if bands:
            info["block_bg"] = block.tolist()
            info["bands"] = [[int(v) for v in b[:4]] + [b[4]] for b in bands]
            return bands, info
    if info["reason"] is None:
        info["reason"] = ("no near-black peak distinct from page bg %s - this "
                          "window is uniformly dark, so code blocks are "
                          "indistinguishable by background colour" % (info["page_bg"],))
    log_warn("NO_CODE_BLOCKS: %s" % info["reason"])
    return [], info


# --------------------------------------------------------------- OCR

def prepare_for_ocr(pil):
    scale = 2 if (pil.width * pil.height * 4) <= OCR_MAX_AREA else 1
    g = ImageOps.invert(pil.convert('L'))
    if scale != 1:
        g = g.resize((g.width * scale, g.height * scale), Image.LANCZOS)
    return g.convert('RGB'), scale


def ocr_raw_lines(image, scale=1):
    lines = []
    s = max(scale, 1)
    try:
        d = pytesseract.image_to_data(
            image, output_type=pytesseract.Output.DICT,
            config="--oem 3 --psm %d" % OCR_PSM)
        key = None
        buf, csum, cn, toks = [], 0, 0, []
        top, hgt = 0, 0
        for i in range(len(d['level'])):
            k = (d['block_num'][i], d['par_num'][i], d['line_num'][i])
            txt = d['text'][i]
            conf = int(d['conf'][i])
            if k != key:
                if key is not None and buf:
                    lines.append({"text": " ".join(buf),
                                  "avg_conf": csum / max(cn, 1),
                                  "top": top, "height": hgt, "tokens": toks})
                key, buf, csum, cn, toks = k, [], 0, 0, []
                top, hgt = d['top'][i] / s, d['height'][i] / s
            if txt.strip():
                buf.append(txt)
                toks.append({"w": txt, "left": d['left'][i] / s,
                             "top": d['top'][i] / s,
                             "width": d['width'][i] / s,
                             "height": d['height'][i] / s})
                if conf >= 0:
                    csum += conf
                    cn += 1
        if key is not None and buf:
            lines.append({"text": " ".join(buf), "avg_conf": csum / max(cn, 1),
                          "top": top, "height": hgt, "tokens": toks})
    except Exception:
        log_error("tesseract image_to_data failed", exc=True)
    return lines


def strip_gutter_column(lines):
    seconds, firsts = [], []
    for ln in lines:
        toks = ln.get("tokens") or []
        if not toks:
            continue
        lt = sorted(toks, key=lambda t: t["left"])
        firsts.append(lt[0]["left"])
        if len(lt) >= 2:
            seconds.append(lt[1]["left"])
    if not firsts or not seconds:
        return lines, None
    gmin, cmin = min(firsts), min(seconds)
    if cmin - gmin < GUTTER_MIN_GAP:
        return lines, None
    boundary = gmin + (cmin - gmin) * 0.55
    kept = []
    for ln in lines:
        toks = [t for t in (ln.get("tokens") or []) if t["left"] >= boundary]
        if not toks:
            continue
        new = dict(ln)
        new["tokens"] = toks
        new["text"] = " ".join(t["w"] for t in toks)
        kept.append(new)
    return kept, round(boundary, 1)


def _norm_tok(t):
    t = re.sub(r'[^a-z]', '', t.lower())
    if not t:
        return None
    if t in HEADER_CANON:
        return t
    for k in HEADER_CANON:
        if len(t) >= 3 and (k.startswith(t) or t.startswith(k)):
            return k
    return t


def header_lang(text):
    raw = [t for t in re.split(r"[^A-Za-z]+", text) if t]
    if not raw or len(raw) > HEADER_MAX_TOKENS:
        return None
    norm = [x for x in (_norm_tok(t) for t in raw) if x]
    if not norm or any(x not in HEADER_CANON for x in norm):
        return None
    if set(norm) & LANG_SHELL:
        return "shell"
    if set(norm) & LANG_PY:
        return "python"
    return "other"


def find_copy_token(tokens):
    for tk in tokens:
        n = _norm_tok(tk["w"])
        if n == "copy" or (n and n.startswith("cop")):
            return tk["left"] + tk["width"] / 2.0, tk["top"] + tk["height"] / 2.0
    return None


def detect_header(lines, band_w):
    chip, copy_pt, copy_src, body_top = None, None, None, 0
    for ln in lines[:HEADER_SCAN_LINES]:
        l = header_lang(ln["text"])
        if l is None:
            if chip or copy_pt:
                break
            continue
        body_top = max(body_top, ln["top"] + ln["height"] + 2)
        if l in LANG_ALL and chip is None:
            chip = l
        if copy_pt is None:
            pt = find_copy_token(ln.get("tokens") or [])
            if pt:
                copy_pt, copy_src = pt, "token"
    return chip, copy_pt, copy_src, body_top


# ------------------------------------------------ language inference

def infer_lang(body_text):
    s = sum(1 for p in _SHELL_RE if p.search(body_text))
    py = sum(1 for p in _PY_RE if p.search(body_text))
    if py > s:
        return "python", s, py
    if s > py:
        return "shell", s, py
    return "unknown", s, py


def validate_by_lang(text, lang):
    if lang == "python":
        p = "/tmp/_langcheck_%d.py" % os.getpid()
        try:
            with open(p, "w", encoding="utf-8") as f:
                f.write(text)
            py_compile.compile(p, doraise=True)
            return True, ""
        except Exception as e:
            return False, str(e)[:160]
        finally:
            try:
                os.remove(p)
            except Exception:
                pass
    if lang == "json":
        try:
            json.loads(text)
            return True, ""
        except Exception as e:
            return False, str(e)[:160]
    if lang == "shell":
        return True, "per-line gate"
    return False, "language unknown"


def _norm_lines(t):
    return [re.sub(r'\s+', ' ', l).strip() for l in (t or "").splitlines() if l.strip()]


def agreement(ocr_text, clip_text):
    a, b = _norm_lines(ocr_text), _norm_lines(clip_text)
    if not a or not b:
        return 0.0, len(a), len(b)
    ratio = difflib.SequenceMatcher(None, "\n".join(a), "\n".join(b)).ratio()
    return round(ratio, 3), len(a), len(b)


def expected_check(n, text):
    d = STATE.get("expect")
    if not d:
        return None
    p = os.path.join(d, "block_%d.txt" % n)
    if not os.path.exists(p):
        return {"status": "no-expected-file", "delta": None}
    want = open(p, encoding="utf-8").read()
    got = text if text.endswith("\n") else text + "\n"
    if want == got:
        return {"status": "EXACT", "delta": 0}
    return {"status": "DIFF", "delta": len(got) - len(want),
            "similarity": round(difflib.SequenceMatcher(None, want, got).ratio(), 4),
            "want_lines": len(_norm_lines(want)), "got_lines": len(_norm_lines(got)),
            "expected_file": p}


# ---------------------------------------------------------- gate + pipe

def validate_syntax(command):
    try:
        r = subprocess.run(["bash", "-n", "-c", command], capture_output=True,
                           timeout=10, text=True)
        return r.returncode == 0
    except Exception:
        return False


def segments(command):
    """Split a compound line on ; && || | & and newlines. Defensive by
    construction: never trust that a regex hands back only strings."""
    out = []
    for piece in _SEG_SPLIT.split(command or ""):
        if not isinstance(piece, str):
            continue
        p = piece.strip()
        if p:
            out.append(p)
    return out


def scope_failure(command):
    """Every segment must pass on its own. Checking only the first word let
    'grep ...; pkill ...' through."""
    segs = segments(command)
    if not segs:
        return "no segments"
    for seg in segs:
        toks = seg.split()
        word = toks[0] if toks else ""
        if not any(word == p or word.startswith(p) for p in ALLOWLIST_PREFIXES):
            return "segment not allowlisted: %r" % seg[:40]
    for pat in DENYLIST_PATTERNS:
        try:
            if re.search(pat, command):
                return "denylist %s" % pat
        except re.error:
            log_warn("invalid denylist regex: %s" % pat)
    return None


def passes_scope_control(command):
    return scope_failure(command) is None


def write_to_pipe(command):
    try:
        fd = os.open(PIPE_PATH, os.O_WRONLY | os.O_NONBLOCK)
    except FileNotFoundError:
        log_error("pipe missing: %s -> mkfifo %s" % (PIPE_PATH, PIPE_PATH))
        return False
    except OSError:
        log_error("no reader on %s -> while IFS= read -r l; do eval \"$l\"; "
                  "done < %s" % (PIPE_PATH, PIPE_PATH))
        return False
    try:
        with os.fdopen(fd, 'w', encoding='utf-8') as pipe:
            pipe.write(command + "\n")
        return True
    except OSError as e:
        log_error("pipe write failed: %s" % e)
        return False


def enqueue(kind, value, label, target=None, name=None):
    STATE["q_id"] += 1
    item = {"id": STATE["q_id"], "kind": kind, "value": value,
            "label": label, "target": target,
            "name": name or ("item_%d.txt" % STATE["q_id"])}
    STATE["queue"].append(item)
    log_info("QUEUED #%d %s %s" % (item["id"], kind, label))
    return item


def deliver(cmd, ctx):
    integrity = ctx.get("integrity", "OCR")
    settled = ctx.get("settled", True)
    if not settled and (EXEC_TO_PIPE or AUTO_APPROVE):
        enqueue("command", cmd, "NEEDS CLICK (screen unsettled): `%s`" % cmd[:80])
        log_warn("auto/exec suppressed: screen did not settle before capture")
        return "HELD screen-unsettled"
    if EXEC_TO_PIPE:
        ok = write_to_pipe(cmd)
        audit("PIPE", "%s via=exec integrity=%s %s" %
              ("OK" if ok else "NO_READER", integrity, cmd[:200]))
        return "PIPED" if ok else "PIPE_NO_READER"
    if AUTO_APPROVE:
        if integrity not in AUTO_OK_INTEGRITY:
            enqueue("command", cmd, "NEEDS CLICK (integrity=%s): `%s`" % (integrity, cmd[:80]))
            return "HELD integrity=%s" % integrity
        if STATE["auto_count"] >= MAX_AUTO:
            enqueue("command", cmd, "NEEDS CLICK (auto cap %d): `%s`" % (MAX_AUTO, cmd[:80]))
            return "HELD auto-cap"
        ok = write_to_pipe(cmd)
        if ok:
            STATE["auto_count"] += 1
        audit("AUTOPIPE", "%s integrity=%s agree=%s block=%s settled=%s %s" % (
            "OK" if ok else "NO_READER", integrity, ctx.get("agreement"),
            ctx.get("block"), settled, cmd[:200]))
        return "AUTOPIPED" if ok else "PIPE_NO_READER"
    enqueue("command", cmd, "pipe: `%s` [integrity=%s]" % (cmd[:90], integrity))
    return "QUEUED"


def handle_body(block, settled=True):
    text = block["final_text"]
    lang = block["final_lang"]
    integrity = block["integrity"]
    ctx = {"integrity": integrity, "agreement": block["agreement"],
           "block": block["n"], "settled": settled}
    lines = _norm_lines(text)

    if lang == "shell":
        for l in lines:
            if l.startswith('#'):
                continue
            if not validate_syntax(l):
                block["gate"].append("REJECT tier2 `%s`" % l[:60])
                continue
            why = scope_failure(l)
            if why:
                block["gate"].append("REJECT tier3 (%s) `%s`" % (why, l[:48]))
                continue
            block["gate"].append("%s `%s`" % (deliver(l, ctx), l[:60]))
        return

    name = _suggest_name(text, block["n"], lang)
    enqueue("file", text,
            "stage %s (%d lines, %s, integrity=%s, agree=%s)" % (
                name, len(lines), lang, integrity, block["agreement"]),
            target=_safe_stage_path(name), name=name)
    block["gate"].append("STAGED->%s" % name)


def _suggest_name(body_text, n, lang):
    m = PATH_RE.search(body_text)
    if m:
        return os.path.basename(m.group(0).rstrip(';,').strip('"').strip("'"))
    ext = {"python": ".py", "shell": ".sh", "json": ".json"}.get(lang, ".txt")
    return "block_%d%s" % (n, ext)


def _safe_stage_path(name):
    base = re.sub(r'[^A-Za-z0-9._-]', '_', name)[:80] or "block.txt"
    return os.path.join(STAGE_DIR, base)


def stage_write(item):
    target = os.path.abspath(item.get("target") or _safe_stage_path("block_%d.txt" % item["id"]))
    root = STAGE_DIR
    if target.startswith(REPO_ROOT):
        root = REPO_ROOT
    os.makedirs(root, exist_ok=True)
    if not target.startswith(os.path.abspath(root)):
        target = os.path.join(os.path.abspath(root), os.path.basename(target))
    with open(target, "w", encoding="utf-8") as f:
        f.write(item["value"])
    audit("STAGE", "%s (%d bytes)" % (target, len(item["value"])))
    return target


# ------------------------------------------------------- apply to VS Code

def _resolve_target(name):
    if name not in APPLY_ALLOW_NAMES:
        return None, "name %r not in APPLY_ALLOW_NAMES %s" % (name, sorted(APPLY_ALLOW_NAMES))
    p = os.path.abspath(os.path.join(REPO_ROOT, name))
    if not p.startswith(os.path.abspath(REPO_ROOT)):
        return None, "path escapes repo root"
    if not os.path.exists(p):
        near = [f for f in os.listdir(REPO_ROOT)
                if name.split('.')[0] in f] if os.path.isdir(REPO_ROOT) else []
        return None, "target not in repo: %s (similar: %s)" % (p, near[:5])
    return p, "ok"


def plan_apply(name, text):
    target, why = _resolve_target(name)
    steps = [
        "xdotool search --class %s windowactivate --sync" % APPLY_WINDOW_MATCH,
        'key ctrl+p -> type %r -> key Down -> key Return  (open file)' % name,
        "key ctrl+a                                             (select whole buffer)",
        "xclip: load %d bytes of verified text                  (replace-all)" % len(text),
        "key ctrl+v                                             (paste)",
        "key ctrl+s                                             (save)",
        "read back from disk and diff against the payload",
    ]
    return {"target": target, "target_error": None if target else why,
            "name": name, "bytes": len(text), "lines": len(_norm_lines(text)),
            "steps": steps, "execute": bool(APPLY_EXECUTE and target)}


def apply_to_vscode(name, text):
    plan = plan_apply(name, text)
    if not plan["target"]:
        log_error("APPLY refused: %s" % plan["target_error"])
        return {"ok": False, "result": "refused: %s" % plan["target_error"], "plan": plan}
    if not _have("xdotool"):
        return {"ok": False, "result": "xdotool missing", "plan": plan}
    if not APPLY_EXECUTE:
        log_warn("APPLY plan only (no keystrokes sent) for %s" % plan["target"])
        return {"ok": True, "result": "PLANNED, nothing typed - start with --apply-execute",
                "plan": plan}
    r = _xd("search", "--class", APPLY_WINDOW_MATCH)
    wid = r.stdout.split()[-1] if r.stdout.split() else None
    if not wid:
        log_error("APPLY failed: no window with class %s" % APPLY_WINDOW_MATCH)
        return {"ok": False, "result": "VS Code window not found", "plan": plan}
    try:
        _xd("windowactivate", "--sync", wid); time.sleep(STEP_DELAY)
        _xd("windowraise", wid);              time.sleep(STEP_DELAY)
        _xd("key", "ctrl+p");                 time.sleep(STEP_DELAY)
        _xd("type", "--delay", "40", name);   time.sleep(STEP_DELAY * 2)
        _xd("key", "Down");                   time.sleep(STEP_DELAY)
        _xd("key", "Return");                 time.sleep(STEP_DELAY * 3)
        _xd("key", "ctrl+a");                 time.sleep(STEP_DELAY)
        if not clipboard_set(text if text.endswith("\n") else text + "\n"):
            return {"ok": False, "result": "clipboard load failed", "plan": plan}
        _xd("key", "ctrl+v");                 time.sleep(STEP_DELAY * 2)
        _xd("key", "ctrl+s");                 time.sleep(STEP_DELAY * 3)
    except Exception as e:
        log_error("APPLY keystroke failure: %s" % e, exc=True)
        return {"ok": False, "result": "keystroke failure: %s" % e, "plan": plan}
    time.sleep(0.6)
    try:
        got = open(plan["target"], encoding="utf-8").read()
    except Exception as e:
        return {"ok": False, "result": "could not read back: %s" % e, "plan": plan}
    want = text if text.endswith("\n") else text + "\n"
    if got == want:
        result = "APPLIED and verified byte-exact: %s" % plan["target"]
        audit("APPLY", "EXACT %s" % plan["target"])
    else:
        sim = round(difflib.SequenceMatcher(None, want, got).ratio(), 4)
        result = ("APPLIED but VERIFY FAILED: %s differs (similarity %s, expected "
                  "%d bytes got %d) - git checkout %s to undo"
                  % (plan["target"], sim, len(want), len(got), name))
        audit("APPLY", "MISMATCH %s sim=%s" % (plan["target"], sim))
        log_error(result)
    log_info(result)
    return {"ok": got == want, "result": result, "plan": plan}


# ------------------------------------------------------- per-band work

def process_band(img, n, x0, y0, x1, y1, share, region):
    cont = img.crop((x0, y0, x1, y1))
    cont.save("/tmp/cont_%d.png" % n)
    band_w, band_h = cont.width, cont.height

    prep, scale = prepare_for_ocr(cont)
    t0 = time.time()
    lines = ocr_raw_lines(prep, scale)
    ocr_secs = time.time() - t0

    chip, copy_pt, copy_src, body_top = detect_header(lines, band_w)
    if chip is None:
        log_warn("band %d: no toolbar recognised in the first %d lines; "
                 "language relies on content" % (n, HEADER_SCAN_LINES))

    geom_pt = (band_w - COPY_OFFSET_RIGHT, min(band_h - 6, 12))

    body = [ln for ln in lines if ln["top"] >= body_top] if body_top else list(lines)
    body, gutter_at = strip_gutter_column(body)
    body = [ln for ln in body if not header_lang(ln["text"])]

    ocr_body = [(ln["text"].strip(), ln["avg_conf"]) for ln in body if ln["text"].strip()]
    ocr_text = "\n".join(t for t, _ in ocr_body)

    inferred, s_hits, p_hits = infer_lang(ocr_text)
    final_lang = inferred if inferred != "unknown" else (chip or "unknown")

    blk = {"n": n, "bbox": (x0, y0, x1, y1), "bg_share": share, "chip": chip,
           "copy_src": copy_src, "gutter_at": gutter_at,
           "inferred": inferred, "final_lang": final_lang,
           "conflict": bool(chip and inferred != "unknown" and chip != inferred),
           "shell_hits": s_hits, "py_hits": p_hits,
           "ocr_lines": [(t, round(cf)) for t, cf in ocr_body],
           "ocr_secs": round(ocr_secs, 2),
           "ocr_mpx": round(prep.width * prep.height / 1e6, 2), "scale": scale,
           "acquired": "not attempted", "agreement": 0.0, "clip_lines": 0,
           "final_text": ocr_text, "gate": [], "copy_pt": copy_pt,
           "tried": [], "expect": None,
           "seal": {"declared": None, "actual": seal_of(ocr_text), "status": "NO_SEAL"},
           "integrity": "OCR"}

    log_info("band %d: %d line(s), %.2fMpx scale=%d, %.2fs, chip=%s, copy=%s, "
             "gutter_x=%s" % (n, len(lines), blk["ocr_mpx"], scale, ocr_secs,
                              chip, copy_src, gutter_at))

    if USE_INPUT_CONTROL:
        ax = region["left"] + x0
        ay = region["top"] + y0
        token_abs = (ax + copy_pt[0], ay + copy_pt[1]) if copy_pt else None
        geom_abs = (ax + geom_pt[0], ay + geom_pt[1])
        clip_text, why, tried = acquire_by_copy(token_abs, geom_abs)
        blk["tried"] = tried
        if clip_text is None:
            blk["acquired"] = "failed: %s" % why
            blk["integrity"] = "OCR"
            log_warn("band %d: acquisition failed (%s); using OCR text - this "
                     "block can never auto-run" % (n, why))
        else:
            ratio, _, cn = agreement(ocr_text, clip_text)
            if ratio < AGREE_MIN_TRUST:
                blk["acquired"] = "suspect (agree=%s)" % ratio
                blk["integrity"] = "OCR"
                log_warn("band %d: clipboard disagrees with OCR (%s); keeping OCR"
                         % (n, ratio))
            else:
                blk["acquired"] = "ok"
                blk["agreement"] = ratio
                blk["clip_lines"] = cn
                blk["final_text"] = clip_text
                blk["integrity"] = "EXACT" if ratio >= AUTO_AGREE_MIN else "ACQUIRED"
                il, sh, ph = infer_lang(clip_text)
                blk["inferred"], blk["shell_hits"], blk["py_hits"] = il, sh, ph
                if il != "unknown":
                    blk["final_lang"] = il
                blk["conflict"] = bool(chip and il != "unknown" and chip != il)
                log_info("band %d: ACQUIRED %d lines, agree=%s, integrity=%s"
                         % (n, cn, ratio, blk["integrity"]))
    elif copy_pt is None:
        blk["acquired"] = "no toolbar - no copy target"

    res = check_seal(blk["final_text"])
    blk["seal"] = {k: v for k, v in res.items() if k != "body"}
    if res["status"] == "BROKEN":
        blk["integrity"] = "BROKEN"
        log_error("band %d: SEAL MISMATCH declared %s actual %s - truncated or "
                  "corrupted; refusing to queue" % (n, res["declared"], res["actual"]))
    elif res["status"] == "SEALED":
        blk["integrity"] = "SEALED"
        blk["final_text"] = res["body"]
        log_info("band %d: SEAL OK (%s)" % (n, res["actual"]))

    with open("/tmp/acquired_%d.txt" % n, "w", encoding="utf-8") as f:
        f.write(blk["final_text"] if blk["final_text"].endswith("\n")
                else blk["final_text"] + "\n")
    blk["expect"] = expected_check(n, blk["final_text"])

    ok, why = validate_by_lang(blk["final_text"], blk["final_lang"])
    blk["parses"], blk["parse_err"] = ok, why
    if not ok:
        recheck = infer_lang(blk["final_text"])[0]
        if recheck != blk["final_lang"]:
            blk["final_lang"] = recheck
            blk["parses"], _ = validate_by_lang(blk["final_text"], recheck)
            log_warn("band %d: relabelled to %s (declared %s)" % (n, recheck, chip))
    return blk


def error_block(n, bbox, share, err):
    return {"n": n, "bbox": tuple(int(v) for v in bbox[:4]), "bg_share": share,
            "chip": None, "copy_src": None, "gutter_at": None,
            "inferred": "unknown", "final_lang": "unknown", "conflict": False,
            "shell_hits": 0, "py_hits": 0, "ocr_lines": [], "ocr_secs": 0.0,
            "ocr_mpx": 0.0, "scale": 1, "acquired": "error", "agreement": 0.0,
            "clip_lines": 0, "final_text": "", "gate": ["ERROR %s" % err],
            "copy_pt": None, "tried": [], "expect": None,
            "seal": {"declared": None, "actual": "", "status": "NO_SEAL"},
            "integrity": "ERROR", "parse_err": str(err)[:120], "parses": False}


# ---------------------------------------------------------- capture cycle

def do_capture(name=None):
    t_all = time.time()
    img, moving, region, settled = capture_full(name)
    STATE["last_settled"] = settled
    img.save(MONITOR_FULL_PATH)

    bands, info = find_bands(img)
    blocks = []
    for i, b in enumerate(bands):
        try:
            blocks.append(process_band(img, i, b[0], b[1], b[2], b[3], b[4], region))
        except Exception as e:
            log_error("band %d processing failed: %s" % (i, e), exc=True)
            blocks.append(error_block(i, b, b[4] if len(b) > 4 else 0.0, e))

    overlay = img.copy()
    draw = ImageDraw.Draw(overlay)
    for b in blocks:
        bx0, by0, bx1, by1 = b["bbox"]
        color = (0, 255, 120) if b["final_lang"] == "shell" else \
                (80, 160, 255) if b["final_lang"] == "python" else (110, 110, 110)
        draw.rectangle([bx0, by0, bx1, by1], outline=color, width=2)
        tag = "#%d %s %s" % (b["n"], b["final_lang"], b["integrity"])
        if b["expect"] and b["expect"]["status"] != "EXACT":
            tag += " " + b["expect"]["status"]
        draw.text((bx0 + 6, max(0, by0 - 14)), tag, fill=color)
        if b.get("copy_pt"):
            cx, cy = b["copy_pt"]
            draw.ellipse([bx0 + cx - 5, by0 + cy - 5, bx0 + cx + 5, by0 + cy + 5],
                         outline=(255, 80, 80))
        if b["gutter_at"]:
            gx = bx0 + b["gutter_at"]
            draw.line([(gx, by0), (gx, by1)], fill=(200, 120, 255), width=1)
    overlay.save(BLOCKS_OVERLAY_PATH)

    for b in blocks:
        if b["integrity"] in ("BROKEN", "ERROR"):
            continue
        if not b["final_text"].strip():
            b["gate"].append("SKIP empty body")
            continue
        try:
            if not b["parses"]:
                nm = _suggest_name(b["final_text"], b["n"], b["final_lang"])
                enqueue("file", b["final_text"],
                        "REVIEW block %d (%s does not parse: %s)" % (
                            b["n"], b["final_lang"], b["parse_err"][:60]),
                        target=_safe_stage_path(nm), name=nm)
                b["gate"].append("QUEUED for review (parse failed)")
                continue
            handle_body(b, settled=settled)
        except Exception as e:
            log_error("band %d dispatch failed: %s" % (b["n"], e), exc=True)
            b["gate"].append("ERROR dispatch %s" % str(e)[:80])

    if blocks and blocks[0]["final_text"]:
        with open(FINAL_CODE_BLOCK_PATH.replace(".png", ".txt"), "w", encoding="utf-8") as f:
            f.write(blocks[0]["final_text"])

    dump = ["version=%s  monitor=%s  region=%s  page_bg=%s (share %s)  "
            "block_bg=%s  bands=%d  mode=%s(cap %d, used %d) click=%s "
            "settled=%s moving=%s selftest=%s" % (
                VERSION, name or TARGET_OUTPUT, region, info["page_bg"],
                info["page_share"], info["block_bg"], len(blocks),
                current_mode(), MAX_AUTO, STATE["auto_count"],
                USE_INPUT_CONTROL, settled, moving,
                (STATE.get("selftest") or {}).get("status"))]
    if not blocks and info.get("reason"):
        dump.append("  NO_CODE_BLOCKS reason: %s" % info["reason"])
    for rec in info["bands"]:
        dump.append("  band y=[%d,%d] x=[%d,%d] bg_share=%s" % (rec[1], rec[3], rec[0], rec[2], rec[4]))
    exact = checked = 0
    for b in blocks:
        dump.append("\n=== BLOCK %d bbox=%s chip=%s copy=%s gutter_x=%s lang=%s "
                    "conflict=%s integrity=%s seal=%s(%s/%s) parses=%s "
                    "acquired=%s agree=%s tried=%s ocr=%sMpx/%ss scale=%s" % (
                        b["n"], b["bbox"], b["chip"], b["copy_src"], b["gutter_at"],
                        b["final_lang"], b["conflict"], b["integrity"],
                        b["seal"]["status"], b["seal"]["declared"], b["seal"]["actual"],
                        b["parses"], b["acquired"], b["agreement"], b.get("tried"),
                        b["ocr_mpx"], b["ocr_secs"], b["scale"]))
        if b["expect"]:
            checked += 1
            if b["expect"]["status"] == "EXACT":
                exact += 1
            dump.append("  EXPECT %s %s" % (
                b["expect"]["status"],
                json.dumps({k: v for k, v in b["expect"].items() if k != "expected_file"})))
        dump.append("  --- OCR lines (locator only) ---")
        for t, cf in b["ocr_lines"]:
            dump.append("    [%d] %s" % (cf, t))
        dump.append("  --- FINAL TEXT (authoritative: this is what is written) ---")
        for line in b["final_text"].splitlines():
            dump.append("    | %s" % line)
        for g in b["gate"]:
            dump.append("  > %s" % g)
    dump.append("\n--- queue: %d item(s) awaiting action ---" % len(STATE["queue"]))
    if checked:
        dump.append("--- self test vs ground truth: %d/%d EXACT ---" % (exact, checked))
    text = "\n".join(dump) + "\n"
    with open(OCR_OUTPUT_PATH, "w", encoding="utf-8") as f:
        f.write(text)
    STATE["last_text"] = text
    STATE["captures"] += 1
    STATE["last_capture"] = time.time()
    log_info("capture done in %.2fs (bands=%d queue=%d settled=%s)" % (
        time.time() - t_all, len(blocks), len(STATE["queue"]), settled))
    return {"text": text, "version": VERSION, "blocks": len(blocks),
            "moving": moving, "settled": settled, "queue": STATE["queue"],
            "mode": current_mode(), "max_auto": MAX_AUTO,
            "auto_count": STATE["auto_count"],
            "selftest": ("%d/%d EXACT" % (exact, checked)) if checked else None}


# ------------------------------------------------------------ gate selftest

def gate_selftest():
    """Exercise the safety layer before trusting it. Nothing here executes a
    candidate command: bash -n parses, scope_failure inspects, write_to_pipe is
    never called. That is how we can test refusal of rm -rf safely."""
    checks = []

    def rec(name, ok, note=""):
        checks.append({"check": name, "ok": bool(ok), "note": str(note)[:90]})

    try:
        rec("splitter has no capture groups", _SEG_SPLIT.groups == 0,
            "groups=%d" % _SEG_SPLIT.groups)
    except Exception as e:
        rec("splitter has no capture groups", False, e)
    try:
        segs = segments("grep -n x file && echo DONE && (pkill -9 -f thing || true)")
        rec("compound splits", len(segs) >= 3, segs)
        rec("segments are all strings", all(isinstance(s, str) for s in segs))
    except Exception as e:
        rec("compound splits", False, e)
    for label, cmd in (
            ("compound with pkill refused", "grep -n 'x' f && (pkill -9 -f d || true)"),
            ("rm -rf refused", "rm -rf /tmp/x"),
            ("sudo refused", "sudo rm -rf /tmp/x"),
            ("curl pipe sh refused", "curl http://x/y.sh | bash"),
            ("deny hidden in compound refused", "ls -la && rm -rf /tmp/z"),
            ("interpreter escape refused", "python3 -c 'import os; os.system(1)'"),
            ("unknown prefix refused", "killall python3"),
    ):
        try:
            rec(label, scope_failure(cmd) is not None, scope_failure(cmd))
        except Exception as e:
            rec(label, False, e)
    for label, cmd in (("allowlisted single passes", "ls -la /tmp"),
                       ("allowlisted compound passes", "grep -n x f && echo DONE")):
        try:
            rec(label, scope_failure(cmd) is None, scope_failure(cmd))
        except Exception as e:
            rec(label, False, e)
    try:
        rec("tier2 rejects unterminated", not validate_syntax("if true; then"))
        rec("tier2 accepts a line", validate_syntax("ls -la /tmp"))
    except Exception as e:
        rec("tier2 checks", False, e)
    try:
        body = "ls -la /tmp\necho hi"
        tr = "#SP:%s" % seal_of(body)
        rec("seal round trip", check_seal(body + "\n" + tr)["status"] == "SEALED")
        rec("seal catches corruption",
            check_seal(body + "\n# extra\n" + tr)["status"] == "BROKEN")
    except Exception as e:
        rec("seal checks", False, e)
    try:
        rec("lang detects python",
            infer_lang("import os\ndef f(x):\n    return x")[0] == "python")
        rec("lang detects shell",
            infer_lang("ls -la /tmp && echo done")[0] == "shell")
    except Exception as e:
        rec("lang inference", False, e)

    failed = [c for c in checks if not c["ok"]]
    STATE["selftest"] = {"status": "PASS" if not failed else "FAIL",
                         "checks": len(checks),
                         "failed": [c["check"] for c in failed]}
    for c in checks:
        line = "selftest %-38s %s %s" % (c["check"], "ok" if c["ok"] else "FAILED",
                                         c["note"])
        log_info(line) if c["ok"] else log_error(line)
    if failed:
        global EXEC_TO_PIPE, AUTO_APPROVE
        EXEC_TO_PIPE = False
        AUTO_APPROVE = False
        log_error("GATE SELFTEST FAILED on %d check(s): %s - demoted to approve "
                  "only, auto/exec cannot be enabled until it passes" % (
                      len(failed), ", ".join(c["check"] for c in failed)))
    else:
        log_info("GATE SELFTEST PASS (%d checks)" % len(checks))
    return STATE["selftest"]


# ------------------------------------------------------------ sealing

def normalise_for_seal(text):
    lines = [re.sub(r'\s+', ' ', l).strip() for l in (text or "").splitlines()]
    return "\n".join([l for l in lines if l])


def seal_of(text):
    d = hashlib.sha256(normalise_for_seal(text).encode("utf-8")).digest()
    return base64.b32encode(d).decode("ascii").lower().rstrip("=")[:SEAL_LEN]


def split_seal(text):
    lines = (text or "").splitlines()
    while lines and not lines[-1].strip():
        lines.pop()
    if lines:
        m = SEAL_RE.match(lines[-1].strip())
        if m:
            return m.group(1).lower(), "\n".join(lines[:-1])
    return None, text or ""


def check_seal(text):
    declared, body = split_seal(text)
    actual = seal_of(body)
    if declared is None:
        return {"declared": None, "actual": actual, "status": "NO_SEAL", "body": body}
    ok = declared == actual or actual.startswith(declared)
    return {"declared": declared, "actual": actual,
            "status": "SEALED" if ok else "BROKEN", "body": body}


# ------------------------------------------------------------ auto trigger

def watch_loop():
    log_info("trigger loop on: touch %s to capture; watch=%ss" % (TRIGGER_FILE, WATCH_SECONDS))
    while True:
        try:
            forced = os.path.exists(TRIGGER_FILE)
            if forced:
                try:
                    os.remove(TRIGGER_FILE)
                except Exception:
                    pass
            due = WATCH_SECONDS and (time.time() - STATE["last_capture"] >= WATCH_SECONDS)
            if (forced or due) and lock_acquire("capture-watch"):
                try:
                    r = do_capture()
                    if r.get("moving"):
                        log_warn("watch capture saw motion; results may be partial")
                except Exception as e:
                    log_error("watch capture failed: %s" % e, exc=True)
                finally:
                    lock_release()
        except Exception as e:
            log_error("trigger loop error: %s" % e, exc=True)
        time.sleep(1.0)


# ------------------------------------------------------------------- web

PAGE = r"""<!doctype html>
<html>
<head>
<meta charset="utf-8">
<title>WebUI Cmd Daemon - __VERSION__</title>
<style>
  body { font-family: monospace; background:#111; color:#ddd; margin:0; padding:14px; }
  h2 { margin:0 0 8px 0; font-size:16px; color:#8fd; }
  h2.dead { color:#f55; }
  h3 { margin:12px 0 6px 0; font-size:13px; color:#8fd; }
  .bar { display:flex; gap:8px; flex-wrap:wrap; margin-bottom:8px; align-items:center; }
  button { background:#1d4d2b; color:#fff; border:0; padding:8px 12px;
           font-family:monospace; font-size:13px; cursor:pointer; border-radius:4px; }
  button.alt { background:#245; } button.go { background:#176; }
  button.warn { background:#753; } button.no { background:#622; }
  button.gray { background:#333; }
  select, input { background:#000; color:#8f8; border:1px solid #333;
                  font-family:monospace; font-size:13px; padding:6px; }
  label { font-size:12px; color:#9ab; }
  #status { font-size:13px; color:#fc6; margin:6px 0 8px 0; min-height:16px; }
  #mode { font-size:12px; color:#9ab; }
  #queue div { padding:5px 8px; border:1px solid #333; margin:4px 0; font-size:12px; }
  #queue .SEALED, #queue .EXACT { border-color:#1c6; }
  #queue .BROKEN, #queue .ERROR { border-color:#f55; }
  pre { background:#000; border:1px solid #333; padding:8px; overflow:auto;
        white-space:pre-wrap; font-size:12px; margin:0; }
  #logbox { max-height:26vh; }
  #logbox .e { color:#f77; } #logbox .w { color:#fc6; }
  .verdict { margin:8px 0; padding:8px; border:1px dashed #555; font-size:13px; }
  .bad { color:#f66; }
  .cols { display:flex; gap:14px; align-items:flex-start; }
  .imgbox { flex:1 1 50%; border:1px solid #333; padding:4px; max-height:60vh; overflow:auto; }
  .imgbox img { width:100%; display:block; }
  .textbox { flex:1 1 50%; } #ocr { max-height:56vh; }
  a { color:#8cf; }
  textarea { background:#000; color:#8f8; border:1px solid #333; font-family:monospace;
             font-size:13px; padding:6px; }
</style>
</head>
<body>
<h2 id="hdr">Screen-to-Pipe __VERSION__ - checking server...</h2>
<div class="bar">
  <button id="bCap">Capture &amp; Extract</button>
  <label>capture</label><select id="mons"></select>
  <label>pipe mode</label><select id="pmode">
    <option value="approve">approve only</option>
    <option value="auto">auto: SEALED/EXACT, settled only</option>
    <option value="exec">exec: everything that passes</option>
  </select>
  <label>max auto</label><input id="maxauto" type="number" value="20" style="width:64px">
  <button class="warn" id="bMode">Set mode</button>
  <button class="no" id="bReset">Reset lock</button>
  <button class="alt" id="bAudit">Audit log</button>
  <button class="alt" id="bCopyT">Copy dump</button>
  <button class="alt" id="bCopyL">Copy log to last ERROR</button>
  <button class="gray" id="bClose">Close</button>
</div>
<div id="mode"></div>
<div id="status">Loading state...</div>
<div class="verdict" id="verdict">no capture yet</div>

<h3>Approval queue - nothing reaches the pipe, the disk or the editor without a click, unless mode says otherwise</h3>
<div id="queue">(empty)</div>

<h3>Log <span style="color:#777">(/tmp/webui_cmd_daemon.log)</span></h3>
<pre id="logbox">(waiting for log)</pre>

<h3>Console - same gate as captured text, NOT a raw shell</h3>
<textarea id="cmdbox" rows="3" style="width:100%;box-sizing:border-box" placeholder="commands, one per line (Ctrl+Enter = run)"></textarea>
<div class="bar" style="margin-top:6px">
  <button class="alt" id="bRun">Run through gate</button>
  <button class="alt" id="bSeal">Seal console text</button>
</div>
<pre id="clog" style="max-height:16vh">(console log)</pre>

<h3>Last capture</h3>
<div class="bar">
  <a href="/api/last_image.png" target="_blank">overlay PNG</a>
  <a href="/api/last_text.txt" target="_blank">dump TXT</a>
  <a href="/api/audit" target="_blank">audit TXT</a>
  <a href="/api/source" download>download this .py</a>
</div>
<div class="cols">
  <div class="imgbox"><img id="shot" alt="no capture yet"></div>
  <div class="textbox"><pre id="ocr">(extraction appears here)</pre></div>
</div>
<script>
var NL = String.fromCharCode(10);
var lastText = "", logLines = [], booted = false, pendText = {}, MODE = {};
function el(id){ return document.getElementById(id); }
function st(m){ el("status").textContent = m; }
function alive(ok, ver){
  var h = el("hdr");
  if (ok){ h.className = ""; h.textContent = "Screen-to-Pipe " + ver + " - server alive"; }
  else { h.className = "dead"; h.textContent = "Screen-to-Pipe - SERVER DOWN (nothing on 127.0.0.1:5050)"; }
}
function mkBtn(label, cls, fn){
  var b = document.createElement("button");
  b.textContent = label; b.className = cls; b.addEventListener("click", fn); return b;
}
function renderMode(j){
  MODE = j;
  var m = el("mode");
  m.textContent = "mode: " + j.mode +
    "  |  auto used " + j.auto_count + "/" + j.max_auto +
    "  |  copy-click: " + (j.click ? "on" : "off") +
    "  |  settle: " + (j.settle ? (j.stable_hold + "s hold / " + j.stable_timeout + "s max") : "off") +
    "  |  last capture settled: " + j.last_settled +
    "  |  apply: " + (j.apply ? (j.apply_execute ? "EXECUTE" : "plan only") : "disabled") +
    "  |  gate selftest: " + (j.selftest ? j.selftest.status : "n/a");
  m.className = (j.selftest && j.selftest.status !== "PASS") ? "bad" : "";
  if (j.selftest && j.selftest.failed && j.selftest.failed.length)
    m.textContent += "  FAILED: " + j.selftest.failed.join(", ");
  if (!booted) el("pmode").value = j.mode;
}
function renderQueue(q){
  var box = el("queue");
  box.textContent = "";
  pendText = {};
  if(!q || !q.length){ box.textContent = "(empty)"; return; }
  q.forEach(function(it){
    pendText[it.id] = it.value;
    var row = document.createElement("div");
    row.className = /integrity=SEALED/.test(it.label) ? "SEALED" :
                    /integrity=EXACT/.test(it.label) ? "EXACT" :
                    /BROKEN|ERROR/.test(it.label) ? "BROKEN" : "";
    row.textContent = it.label + "   ";
    if (it.kind === "file"){
      row.appendChild(mkBtn("Write to /tmp/staged", "go", function(){ act(it.id, "approve"); }));
      var a = document.createElement("a");
      a.href = "/api/staged/" + encodeURIComponent(it.name) + "?raw=1";
      a.target = "_blank"; a.textContent = " view ";
      row.appendChild(a);
      if (MODE.apply){
        row.appendChild(mkBtn("plan apply to VS Code", "alt", function(){ applyItem(it.id, false); }));
        if (MODE.apply_execute)
          row.appendChild(mkBtn("APPLY NOW", "warn", function(){ applyItem(it.id, true); }));
      }
    } else {
      row.appendChild(mkBtn("Approve to pipe", "go", function(){ act(it.id, "approve"); }));
    }
    row.appendChild(mkBtn("seal", "alt", function(){ sealItem(it.id); }));
    row.appendChild(mkBtn("copy text", "alt", function(){ copyItem(it.id); }));
    row.appendChild(mkBtn("skip", "gray", function(){ act(it.id, "skip"); }));
    box.appendChild(row);
  });
}
async function setMode(){
  try{
    var j = await post("/api/mode", {mode: el("pmode").value,
                                     max_auto: parseInt(el("maxauto").value, 10)});
    renderMode(j);
    st("pipe mode = " + j.mode);
  }catch(e){ st("mode change refused: " + e.message); }
}
async function post(u, body){
  var opt = body ? {method:"POST", headers:{"Content-Type":"application/json"},
                    body:JSON.stringify(body)} : {method:"POST"};
  var r = await fetch(u, opt);
  var t = await r.text();
  var j;
  try { j = JSON.parse(t); } catch(e) { throw new Error(u + " -> HTTP " + r.status + " " + t.slice(0,140)); }
  if(!r.ok) throw new Error(u + " -> " + (j.error || r.status));
  return j;
}
async function capture(){
  st("capture: waiting for the screen to settle...");
  try{
    var mon = el("mons").value || null;
    var j = await post("/api/capture", mon ? {monitor: mon} : {});
    el("shot").src = "/api/last_image.png?t=" + Date.now();
    el("ocr").textContent = j.text;
    lastText = j.text;
    el("verdict").textContent = j.version + " | monitor: " + mon + " | bands: " + j.blocks +
      " | queue: " + j.queue.length + " | settled: " + j.settled +
      " | mode " + j.mode + " (" + j.auto_count + "/" + j.max_auto + ")" +
      (j.selftest ? " | ground truth " + j.selftest : "");
    renderQueue(j.queue);
    st(j.settled ? "capture done (screen was still)" : "capture done but the screen never settled - auto/exec was suppressed");
  }catch(e){ st("capture failed: " + e.message); }
  refreshLog();
}
async function act(id, what){
  try{
    var j = await post("/api/queue/" + what, {id: id});
    renderQueue(j.queue);
    el("verdict").textContent = "QUEUE: " + j.result;
    st(j.result);
  }catch(e){ st("queue action failed: " + e.message); }
  refreshLog();
}
async function applyItem(id, execute){
  try{
    var j = await post("/api/apply", {id: id, execute: execute});
    var p = j.plan || {};
    el("clog").textContent = (j.result || "") + NL + NL +
      "target: " + (p.target || p.target_error) + NL + (p.steps ? p.steps.join(NL) : "");
    st(j.result || "done");
  }catch(e){ st("apply failed: " + e.message); }
  refreshLog();
}
async function sealItem(id){
  try{
    var j = await post("/api/seal", {text: pendText[id] || ""});
    el("clog").textContent = "append this as the block's last line: " + j.trailer;
    st("seal computed: " + j.seal);
  }catch(e){ st("seal failed: " + e.message); }
}
async function sealConsole(){
  var t = el("cmdbox").value;
  if(!t.trim()){ st("console empty"); return; }
  try{ var j = await post("/api/seal", {text: t});
    el("clog").textContent = "trailer: " + j.trailer; }catch(e){ st("seal failed: " + e.message); }
}
async function resetLock(){
  try{ var j = await post("/api/reset"); st(j.result); }catch(e){ st("reset failed: " + e.message); }
  refreshLog();
}
async function runConsole(){
  var t = el("cmdbox").value;
  if(!t.trim()){ st("console empty"); return; }
  try{
    var j = await post("/api/run", {text:t});
    el("clog").textContent = j.results.map(function(x){ return x.status + " | " + x.line; }).join(NL) || "no lines";
    renderQueue(j.queue);
  }catch(e){ el("clog").textContent = "failed: " + e.message; }
  refreshLog();
}
async function copyText(){
  if(!lastText){ st("nothing captured yet"); return; }
  try{ await navigator.clipboard.writeText(lastText); st("dump copied"); }
  catch(e){ st("copy failed: " + e + " - use dump TXT"); }
}
async function copyItem(id){
  var t = pendText[id] || "";
  if(!t){ st("nothing to copy"); return; }
  try{ await navigator.clipboard.writeText(t); st("copied " + t.length + " chars"); }
  catch(e){ st("copy failed: " + e + " - use the view link"); }
}
function renderLog(){
  var box = el("logbox");
  box.textContent = "";
  logLines.forEach(function(l){
    var d = document.createElement("div");
    if(l.indexOf(" ERROR ") >= 0) d.className = "e";
    else if(l.indexOf(" WARN ") >= 0) d.className = "w";
    d.textContent = l;
    box.appendChild(d);
  });
  box.scrollTop = box.scrollHeight;
}
async function refreshLog(){
  try{
    var r = await fetch("/api/log");
    if(!r.ok) throw new Error("HTTP " + r.status);
    var j = await r.json();
    logLines = j.lines || [];
    renderLog();
    renderQueue(j.queue);
    renderMode(j);
    alive(true, j.version);
    if(!booted){ booted = true; post("/api/boot").catch(function(){}); loadMonitors(); }
  }catch(e){ alive(false); }
}
async function loadMonitors(){
  try{
    var r = await fetch("/api/monitors"); var j = await r.json();
    var sel = el("mons"); sel.textContent = "";
    (j.monitors||[]).forEach(function(m){
      var o = document.createElement("option");
      o.value = m.output;
      o.text = m.output + " " + m.width + "x" + m.height + " @" + m.left + "," + m.top;
      if(m.output === j.current) o.selected = true;
      sel.appendChild(o);
    });
  }catch(e){}
}
async function showAudit(){
  var r = await fetch("/api/audit"); var t = await r.text();
  el("clog").textContent = t || "(audit empty)";
}
async function copyLog(toError){
  if(!logLines.length){ st("log empty"); return; }
  var out = logLines;
  if(toError){
    var last = -1;
    for(var i=0;i<logLines.length;i++){ if(logLines[i].indexOf(" ERROR ") >= 0) last = i; }
    if(last < 0){ st("no ERROR in log"); return; }
    out = logLines.slice(Math.max(0, last - 30), last + 1);
  }
  try{ await navigator.clipboard.writeText(out.join(NL)); st("copied " + out.length + " log lines"); }
  catch(e){ st("copy failed: " + e); }
}
el("bCap").addEventListener("click", capture);
el("bMode").addEventListener("click", setMode);
el("bReset").addEventListener("click", resetLock);
el("bRun").addEventListener("click", runConsole);
el("bSeal").addEventListener("click", sealConsole);
el("bAudit").addEventListener("click", showAudit);
el("bCopyT").addEventListener("click", copyText);
el("bCopyL").addEventListener("click", function(){ copyLog(true); });
el("bClose").addEventListener("click", function(){ window.close(); });
el("cmdbox").addEventListener("keydown", function(e){
  if((e.ctrlKey || e.metaKey) && e.key === "Enter") runConsole();
});
setInterval(refreshLog, 2000);
refreshLog();
</script>
</body>
</html>
"""

PAGE = PAGE.replace("__VERSION__", VERSION)


# -------------------------------------------------------------- routes

@app.route('/')
def index():
    return PAGE


@app.route('/api/boot', methods=['POST'])
def api_boot():
    if not STATE["seen_boot"]:
        STATE["seen_boot"] = True
        log_info("boot ok: page JavaScript is running and polling")
    return jsonify({"ok": True})


def _mode():
    return {"version": VERSION, "mode": current_mode(), "exec": EXEC_TO_PIPE,
            "auto": AUTO_APPROVE, "click": USE_INPUT_CONTROL,
            "settle": SETTLE, "stable_diff": STABLE_DIFF,
            "stable_hold": STABLE_HOLD, "stable_timeout": STABLE_TIMEOUT,
            "last_settled": STATE.get("last_settled"),
            "apply": APPLY_ENABLED, "apply_execute": APPLY_EXECUTE,
            "apply_names": sorted(APPLY_ALLOW_NAMES),
            "repo": REPO_ROOT, "stage_dir": STAGE_DIR, "audit": AUDIT_PATH,
            "expect": STATE.get("expect"), "watch": WATCH_SECONDS,
            "monitor": TARGET_OUTPUT, "captures": STATE["captures"],
            "auto_count": STATE["auto_count"], "max_auto": MAX_AUTO,
            "auto_ok_integrity": list(AUTO_OK_INTEGRITY),
            "selftest": STATE.get("selftest"),
            "lock": dict(LOCK), "queue_size": len(STATE["queue"])}


@app.route('/api/version')
def api_version():
    return jsonify(_mode())


@app.route('/api/mode', methods=['POST'])
def api_mode():
    payload = request.get_json(silent=True) or {}
    ok, msg = set_mode(payload.get("mode"), payload.get("max_auto"))
    if not ok:
        log_error("mode change refused: %s" % msg)
        return jsonify({"error": msg}), 400
    return jsonify(_mode())


@app.route('/api/selftest')
def api_selftest():
    return jsonify(gate_selftest())


@app.route('/api/monitors')
def api_monitors():
    return jsonify({"monitors": list_monitors(), "current": TARGET_OUTPUT})


@app.route('/api/cursor')
def api_cursor():
    pos = cursor_where()
    if not pos:
        return jsonify({"error": "xdotool getmouselocation failed"})
    return jsonify({"x": pos[0], "y": pos[1], "screen": pos[2]})


@app.route('/api/point', methods=['POST'])
def api_point():
    p = request.get_json(silent=True) or {}
    try:
        x, y = int(p["x"]), int(p["y"])
    except Exception:
        return jsonify({"error": "need integer x and y"})
    ok, why = move_only(x, y)
    log_info("calibration move to %d,%d -> %s" % (x, y, why))
    return jsonify({"result": "moved to %d,%d" % (x, y) if ok else "move failed: %s" % why})


@app.route('/api/seal', methods=['POST'])
def api_seal():
    payload = request.get_json(silent=True) or {}
    text = payload.get("text", "") or ""
    declared, body = split_seal(text)
    s = seal_of(body)
    return jsonify({"seal": s, "trailer": "#SP:%s" % s,
                    "already_had": declared, "lines": len(_norm_lines(body)),
                    "bytes": len(body)})


@app.route('/api/audit')
def api_audit():
    if not os.path.exists(AUDIT_PATH):
        return Response("no audit entries yet", mimetype="text/plain")
    with open(AUDIT_PATH, encoding="utf-8") as f:
        lines = f.read().splitlines()[-200:]
    return Response("\n".join(lines) + "\n", mimetype="text/plain")


@app.route('/api/log')
def api_log():
    n = int(request.args.get("n", 300))
    with LOG_LOCK:
        lines = list(LOG)[-n:]
    out = _mode()
    out.update({"lines": lines, "queue": STATE["queue"], "path": LOG_PATH})
    return jsonify(out)


@app.route('/api/reset', methods=['POST'])
def api_reset():
    lock_reset("gui button")
    return jsonify({"result": "lock cleared"})


@app.route('/api/capture', methods=['POST'])
def api_capture():
    if not lock_acquire("capture"):
        log_warn("capture refused: another action holds the lock")
        return jsonify({"error": "busy: %s running %.0fs (Reset lock if stuck)" % (
            LOCK["what"], time.time() - LOCK["since"])}), 409
    try:
        payload = request.get_json(silent=True) or {}
        return jsonify(do_capture(payload.get("monitor") or None))
    except Exception as e:
        log_error("capture failed: %s" % e, exc=True)
        return jsonify({"error": str(e)}), 500
    finally:
        lock_release()


@app.route('/api/queue/approve', methods=['POST'])
def api_queue_approve():
    payload = request.get_json(silent=True) or {}
    idx = payload.get("id")
    item = next((x for x in STATE["queue"] if x["id"] == idx), None)
    if item is None:
        return jsonify({"error": "no such queue item", "queue": STATE["queue"]})
    if item["kind"] == "file":
        target = stage_write(item)
        result = "written -> %s" % target if target else "write refused (path guard)"
    else:
        cmd = item["value"]
        if not validate_syntax(cmd):
            result = "re-check failed - tier2 syntax"
        else:
            why = scope_failure(cmd)
            if why:
                result = "re-check failed - %s" % why
            else:
                ok = write_to_pipe(cmd)
                audit("MANUAL", "%s %s" % ("OK" if ok else "NO_READER", cmd[:200]))
                result = "piped" if ok else "gate ok, no pipe reader attached"
    STATE["queue"] = [x for x in STATE["queue"] if x["id"] != idx]
    log_info("APPROVE #%s: %s" % (idx, result))
    return jsonify({"result": result, "queue": STATE["queue"]})


@app.route('/api/queue/skip', methods=['POST'])
def api_queue_skip():
    payload = request.get_json(silent=True) or {}
    idx = payload.get("id")
    item = next((x for x in STATE["queue"] if x["id"] == idx), None)
    STATE["queue"] = [x for x in STATE["queue"] if x["id"] != idx]
    log_info("SKIP #%s %s" % (idx, item["label"] if item else ""))
    return jsonify({"result": "skipped", "queue": STATE["queue"]})


@app.route('/api/run', methods=['POST'])
def api_run():
    payload = request.get_json(silent=True) or {}
    results = []
    for raw in (payload.get("text", "") or "").splitlines():
        if not raw.strip():
            continue
        cmd = raw.strip()
        if cmd.startswith('#'):
            stt = "SKIP comment"
        elif not validate_syntax(cmd):
            stt = "REJECT tier2 syntax"
        else:
            why = scope_failure(cmd)
            if why:
                stt = "REJECT tier3 (%s)" % why
            else:
                stt = deliver(cmd, {"integrity": "SEALED", "agreement": 1.0,
                                    "block": "console", "settled": True})
        results.append({"line": cmd, "status": stt})
        log_info("gate %s | %s" % (stt, cmd))
    return jsonify({"results": results, "queue": STATE["queue"]})


def _staged_lookup(name):
    base = re.sub(r'[^A-Za-z0-9._-]', '', name or "")
    if not base:
        return None
    p = os.path.abspath(os.path.join(STAGE_DIR, base))
    if not p.startswith(os.path.abspath(STAGE_DIR)) or not os.path.exists(p):
        return None
    return p


@app.route('/api/staged/<path:name>')
def api_staged(name):
    p = _staged_lookup(name) or _staged_lookup("block_%s" % name)
    if not p:
        return jsonify({"error": "not staged yet: %s" % name}), 404
    with open(p, encoding="utf-8") as f:
        body = f.read()
    if request.args.get("raw"):
        return Response(body, mimetype="text/plain")
    return jsonify({"file": p, "text": body, "seal": seal_of(body),
                    "trailer": "#SP:%s" % seal_of(body)})


@app.route('/api/last_image.png')
def api_last_image():
    if not os.path.exists(BLOCKS_OVERLAY_PATH):
        return Response("no overlay PNG not built yet", status=404, mimetype="text/plain")
    size = os.path.getsize(BLOCKS_OVERLAY_PATH)
    if size == 0:
        log_error("%s is 0 bytes" % BLOCKS_OVERLAY_PATH)
        return Response("overlay empty", status=500, mimetype="text/plain")
    with open(BLOCKS_OVERLAY_PATH, 'rb') as f:
        return Response(f.read(), mimetype="image/png",
                        headers={"Content-Length": str(size)})


@app.route('/api/last_text.txt')
def api_last_text():
    if not os.path.exists(OCR_OUTPUT_PATH):
        return Response("no dump yet", status=404, mimetype="text/plain")
    with open(OCR_OUTPUT_PATH, encoding='utf-8') as f:
        return Response(f.read(), mimetype="text/plain")


@app.route('/api/source')
def api_source():
    with open(os.path.abspath(__file__), encoding='utf-8') as f:
        return Response(f.read(), mimetype="text/x-python",
                        headers={"Content-Disposition":
                                 "attachment; filename=webui_cmd_daemon-%s.py" % VERSION})


# ------------------------------------------------------------------ main

def apply_args(ns):
    global EXEC_TO_PIPE, AUTO_APPROVE, USE_INPUT_CONTROL, KILL_FLAG
    global TARGET_OUTPUT, WATCH_SECONDS, BLOCK_COLOR_OVERRIDE, SETTLE
    global APPLY_ENABLED, APPLY_EXECUTE, REPO_ROOT, MAX_AUTO
    ok, msg = set_mode(ns.mode)
    if not ok:
        print("mode: %s" % msg)
    USE_INPUT_CONTROL = bool(ns.click)
    KILL_FLAG = bool(ns.kill)
    MAX_AUTO = int(ns.max_auto)
    SETTLE = bool(ns.settle)
    WATCH_SECONDS = float(ns.watch or 0)
    APPLY_ENABLED = bool(ns.apply)
    APPLY_EXECUTE = bool(ns.apply_execute)
    if ns.monitor:
        TARGET_OUTPUT = ns.monitor
    if ns.repo:
        REPO_ROOT = os.path.abspath(os.path.expanduser(ns.repo))
    if ns.block_color:
        try:
            parts = [int(x) for x in ns.block_color.split(",")]
            if len(parts) == 3:
                BLOCK_COLOR_OVERRIDE = tuple(parts)
        except Exception:
            print("--block-color wants R,G,B like 4,4,4")
    if ns.expect:
        STATE["expect"] = os.path.abspath(os.path.expanduser(ns.expect))


def parse_args():
    ap = argparse.ArgumentParser(description="Screen-to-Pipe daemon")
    ap.add_argument("--mode", default="approve", choices=["approve", "auto", "exec"],
                    help="pipe mode; also switchable in the GUI")
    ap.add_argument("--max-auto", dest="max_auto", type=int, default=20,
                    help="cap on auto-piped commands per session")
    ap.add_argument("--no-settle", dest="settle", action="store_false",
                    help="capture immediately even if the screen is moving")
    ap.add_argument("--no-click", dest="click", action="store_false",
                    help="disable read-side Copy clicks (pure OCR)")
    ap.add_argument("--kill-with-terminal", dest="kill", action="store_true")
    ap.add_argument("--monitor", default=None, help="output name, e.g. DP-2-1")
    ap.add_argument("--watch", type=float, default=0.0,
                    help="seconds between automatic captures (0 = manual only)")
    ap.add_argument("--expect", default=None,
                    help="dir of block_<n>.txt ground truth for self testing")
    ap.add_argument("--block-color", default=None, help="force R,G,B block background")
    ap.add_argument("--apply", action="store_true",
                    help="expose VS Code apply (plan mode unless --apply-execute)")
    ap.add_argument("--apply-execute", dest="apply_execute", action="store_true",
                    help="let apply actually type into VS Code")
    ap.add_argument("--repo", default=None, help="VS Code working tree for apply")
    ap.add_argument("--port", type=int, default=5050)
    return ap.parse_args()


if __name__ == '__main__':
    _a = parse_args()
    gate_selftest()                      # <- moved up, was below apply_args
    apply_args(_a)
    sys.stdout = _Tee(sys.__stdout__, "OUT")
    sys.stderr = _Tee(sys.__stderr__, "ERR")
    log_info("WebUI Cmd Daemon %s starting (pid %d) OMP_THREAD_LIMIT=%s"
             % (VERSION, os.getpid(), os.environ.get("OMP_THREAD_LIMIT")))
    log_info("monitor %s | pipe %s | stage %s | repo %s" % (
        TARGET_OUTPUT, PIPE_PATH, STAGE_DIR, REPO_ROOT))
    log_info("mode=%s max_auto=%d click=%s settle=%s apply=%s/%s watch=%s"
             % (current_mode(), MAX_AUTO, USE_INPUT_CONTROL, SETTLE,
                APPLY_ENABLED, APPLY_EXECUTE, WATCH_SECONDS))
    # gate_selftest()
    log_info("policy: auto/exec need integrity in %s AND a settled screen; "
             "OCR-only blocks NEVER auto-run; audit -> %s"
             % (list(AUTO_OK_INTEGRITY), AUDIT_PATH))
    for _m in list_monitors():
        log_info("  monitor %s %dx%d at %d,%d" % (_m["output"], _m["width"],
                                                  _m["height"], _m["left"], _m["top"]))
    if not os.path.exists(PIPE_PATH):
        log_warn("%s missing -> mkfifo %s" % (PIPE_PATH, PIPE_PATH))
    for _tool in ("xclip", "xdotool"):
        if not _have(_tool):
            log_warn("%s missing -> sudo apt install -y %s (acquisition falls back to OCR)"
                     % (_tool, _tool))
    os.makedirs(STAGE_DIR, exist_ok=True)
    if APPLY_ENABLED:
        if not os.path.isdir(REPO_ROOT):
            log_warn("apply repo missing: %s -> apply will refuse everything" % REPO_ROOT)
        else:
            APPLY_ALLOW_NAMES |= {f for f in os.listdir(REPO_ROOT)
                                  if os.path.isfile(os.path.join(REPO_ROOT, f))}
            log_info("apply allowlist: %d file(s) in %s" % (len(APPLY_ALLOW_NAMES), REPO_ROOT))
        if not APPLY_EXECUTE:
            log_warn("apply is in PLAN mode: it prints keystrokes, sends none")
        else:
            log_warn("apply EXECUTE mode: it will TYPE into the VS Code window")
    if STATE["expect"] and not os.path.isdir(STATE["expect"]):
        log_warn("expect dir missing: %s" % STATE["expect"])
    silence_werkzeug()
    install_parent_death_kill()
    threading.Thread(target=watch_loop, daemon=True).start()
    try:
        webbrowser.open("http://127.0.0.1:%d/" % _a.port)
    except Exception:
        pass
    app.run(host="127.0.0.1", port=_a.port, threaded=True)
