"""Generate theorem-level kernel queries and validate their responses."""
from pathlib import Path
import re
import sys

files = [Path("Fair.lean"), *sorted(Path("Fair").glob("*.lean"))]
names = []
for file in files:
    src = file.read_text()
    banned = re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|opaque|implemented_by|extern)\b", src)
    if banned:
        raise SystemExit(f"Prohibited construct in {file}")
    decls = re.findall(r"^(?:@\[simp\] )?theorem ([\w.']+)", src, re.M)
    if len(decls) != len(re.findall(r"\b(?:lemma|theorem)\b", src)):
        raise SystemExit(f"Unrecognized theorem declaration in {file}")
    names.extend("FD."+d for d in decls)
if not names or len(set(names)) != len(names):
    raise SystemExit("Empty or duplicate inventory")
queries = "import Fair\n\n"+"".join(f"#print axioms {name}\n" for name in names)
if sys.argv[1:] == ["generate"]:
    Path("Audit.lean").write_text(queries)
    sys.exit()
if Path("Audit.lean").read_text() != queries:
    raise SystemExit("Query list drift")
allowed = {"propext", "Classical.choice", "Quot.sound"}
used = set()
rows = Path("axioms.txt").read_text().splitlines()
if len(rows) != len(names):
    raise SystemExit("Audit length mismatch")
for name, row in zip(names, rows):
    if row == f"'{name}' does not depend on any axioms":
        continue
    entry = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", row)
    if not entry or entry[1] != name:
        raise SystemExit(f"Unexpected audit line {row}")
    used.update(entry[2].split(", "))
if used - allowed:
    raise SystemExit(f"Unexpected dependencies {used - allowed}")
print(f"PASS | {len(names)} theorems | "+", ".join(sorted(used)))
