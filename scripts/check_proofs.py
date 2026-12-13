"""Run with lake env python3 scripts/check_proofs.py. Check each module in isolation."""

import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / ".lake" / "proof-audit"
INSPECT = (ROOT / "scripts/InspectProofs.lean").read_text()
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def context():
    paths = ["lean-toolchain", "lake-manifest.json", "lakefile.lean",
             "scripts/InspectProofs.lean", "scripts/check_proofs.py"]
    return digest(b"\0".join((ROOT / path).read_bytes() for path in paths))


def check(path):
    source = path.read_bytes()
    result = subprocess.run(
        ["lean", "-DautoImplicit=false", "--json", "--stdin"], cwd=ROOT,
        input=source.decode() + "\n" + INSPECT, text=True, capture_output=True,
        env={**os.environ, "LEAN_NUM_THREADS": "1"}, timeout=300,
    )
    proofs = []
    errors = []
    for line in result.stdout.splitlines():
        msg = json.loads(line)
        data = msg["data"]
        if msg["severity"] == "error":
            errors.append(f'{msg["pos"]["line"]}: {data}')
        elif data.startswith("NSFORGE|"):
            _, name, number, deps = data.split("|")
            axioms = sorted(filter(None, deps.strip("[]").split(", ")))
            proofs.append({"line": int(number), "name": name.replace("_private._stdin.", "_private." + path.stem + "."),
                           "axioms": axioms})
    if result.returncode and not errors:
        errors.append(result.stderr or f"lean exited {result.returncode}")
    record = {"source": digest(source), "context": context(), "errors": errors,
              "proofs": sorted(proofs, key=lambda p: (p["line"], p["name"]))}
    (CACHE / (path.stem + ".json")).write_text(json.dumps(record, ensure_ascii=False))
    passed = not errors and all(set(p["axioms"]) <= STANDARD for p in proofs)
    print("PASS" if passed else "FAIL", path.stem, len(proofs), len(errors), flush=True)
    return passed


def main():
    toolchain = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    version = subprocess.check_output(["lean", "--version"], text=True)
    if not version.startswith(f"Lean (version {toolchain},"):
        raise SystemExit(f"wrong toolchain: {version}")
    CACHE.mkdir(parents=True, exist_ok=True)
    sources = sorted((ROOT / "lean").glob("*.lean"))
    if not sys.argv[1:]:
        raise SystemExit("Pass only the affected module names to pre-commit.")
    if sys.argv[1:]:
        sources = [p for p in sources if p.stem in sys.argv[1:]]
        if len(sources) != len(set(sys.argv[1:])):
            raise SystemExit("unknown module")
    if not sources:
        raise SystemExit("no sources")
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("PROOF_JOBS", 3))) as pool:
        ok = list(pool.map(check, sources))
    print(f"{sum(ok)}/{len(ok)} modules passed")
    return int(not all(ok))


if __name__ == "__main__":
    sys.exit(main())
