"""Check declarations, audit output and versions after the Lean build."""
from pathlib import Path
import json
import re
import subprocess

def require(condition, message):
    if not condition:
        raise SystemExit(message)

logs = Path(".lake/review")
build = (logs / "build.log").read_text()
require("Lean (version 4.19.0," in build, "Unexpected Lean toolchain")
for pkg in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    path = Path(".lake/packages") / pkg["name"]
    rev = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    require(rev == pkg["rev"], f"Revision mismatch for {path}")
    print(pkg["name"], rev)

expected = set()
modules = sorted(Path("Infinite").glob("*.lean")) + [Path("Infinite.lean")]
for path in modules + [Path("Audit.lean")]:
    source = path.read_text()
    bad = re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|extern)\b", source)
    require(not bad, f"Review forbidden token in {path}: {bad}")
    expected.update("Infinite." + name for name in
                    re.findall(r"^(?:def|theorem) (\w+)", source, re.M))
for path in modules:
    name = ".".join(path.with_suffix("").parts)
    require(f"Built {name}\n" in build, f"No fresh build recorded for {name}")
required = {"Infinite.lower", "Infinite.lower_general", "Infinite.pair_lower",
            "Infinite.sharp_trace", "Infinite.five", "Infinite.projection"}
require(required <= expected, "Missing required declarations")
seen = set()
allowed = {"propext", "Classical.choice", "Quot.sound"}
for line in (logs / "axioms.log").read_text().splitlines():
    if not line.startswith("'Infinite."):
        continue
    match = re.fullmatch(r"'(Infinite\.\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
    require(match, f"Unexpected audit line {line}")
    name, deps = match.groups()
    require(name not in seen, f"Duplicate {name}")
    seen.add(name)
    used = set(deps.split(", ")) if deps else set()
    require(used <= allowed, f"Unexpected dependencies {line}")
require(seen == expected, f"Declaration mismatch {seen ^ expected}")
print(f"PASS. Rebuilt {len(modules)} modules and checked {len(seen)} declarations.")
