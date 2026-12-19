#!/usr/bin/env bash
# Compare this release with two clean source-only builds.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
sha256sum --check --quiet SHA256SUMS.txt
export PACKAGES_DIR="$PWD/.lake/packages"
[[ -d "$PACKAGES_DIR/mathlib" ]]
work="$(mktemp -d .lake/replay.XXXXXXXX)"
trap 'rm -rf -- "$work"' EXIT
for run in first second; do
    dest="$work/$run"
    mkdir -p "$dest/Fair"
    cp Fair/*.lean "$dest/Fair/"
    cp .gitignore Fair.lean README.md assumptions.tsv audit.py build.sh lake-manifest.json \
        lakefile.toml lean-toolchain main.tex replay.sh verify.py "$dest/"
    (cd "$dest" && ./build.sh) >".lake/$run-build.log" 2>&1 || {
        tail -40 ".lake/$run-build.log" >&2
        exit 1
    }
    for output in Audit.lean main.pdf axioms.txt verification.txt SHA256SUMS.txt; do
        cmp "$output" "$dest/$output"
    done
    echo "PASS | $run source-only build | all generated outputs match"
done
sha256sum main.pdf axioms.txt verification.txt SHA256SUMS.txt
printf 'PASS | %s manifest entries | two clean replays\n' "$(wc -l < SHA256SUMS.txt)"
