#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C TZ=UTC SOURCE_DATE_EPOCH=1704067200 LEAN_NUM_THREADS=3
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$HOME/.local/bin:$PATH"
mkdir -p .lake
cache="${PACKAGES_DIR:-../mathlib-cache}"
if [[ ! -e .lake/packages && ! -L .lake/packages && -d "$cache" ]]; then
    if [[ "$cache" = /* ]]; then
        ln -s "$cache" .lake/packages
    else
        ln -s "../$cache" .lake/packages
    fi
fi
lean --version | grep -F 'version 4.33.1,'
tectonic --version | grep -F '0.17.0'
if [[ ! -e .lake/packages ]]; then
    lake exe cache get
fi
python3 - <<'PY'
import json, pathlib, subprocess
for p in json.load(open("lake-manifest.json"))["packages"]:
    base = pathlib.Path(".lake/packages") / p["name"]
    if (base / ".git").exists():
        actual = subprocess.check_output(["git","-C",base,"rev-parse","HEAD"], text=True).strip()
        if actual != p["rev"]:
            raise SystemExit("Unexpected dependency revision for "+p["name"])
PY
lake build Fair
python3 audit.py generate
lake env lean Audit.lean > .lake/audit.out
mv .lake/audit.out axioms.txt
python3 audit.py
python3 -I verify.py | tee verification.txt
tectonic -C -Z deterministic-mode --keep-logs main.tex > .lake/typeset.log 2>&1 || {
    tail -25 .lake/typeset.log >&2
    exit 1
}
mv main.log .lake/main.log
if grep -E 'Overfull|Underfull|Warning|Missing character|undefined references' .lake/main.log; then
    exit 1
fi
pages="$(pdfinfo main.pdf | awk '/^Pages:/ {print $2}')"
[[ "$pages" = 12 ]]
pdftotext main.pdf .lake/manuscript.txt
python3 - <<'PY'
from pathlib import Path
import os, re
files = [p for p in Path(".").rglob("*") if ".lake" not in p.parts and p.is_file()]
files.append(Path(".lake/manuscript.txt"))
for p in files:
    if ".git" in p.parts:
        continue
    raw = p.read_bytes()
    if (os.fsencode(Path.home()) in raw or
        re.search(rb"/(?:home|Users)/[^ /]+/|[\w.+-]+@[\w.-]+\.[A-Za-z]{2,}", raw)):
        raise SystemExit(f"Unexpected local identifier in {p}")
PY
printf 'PASS | %s pages | deterministic typesetting\n' "$pages"
sha256sum .gitignore Audit.lean Fair.lean Fair/*.lean README.md assumptions.tsv audit.py \
    axioms.txt build.sh lake-manifest.json lakefile.toml lean-toolchain main.pdf main.tex \
    replay.sh verification.txt verify.py > SHA256SUMS.txt
sha256sum --check SHA256SUMS.txt
