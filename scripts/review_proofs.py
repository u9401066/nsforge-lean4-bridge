"""Bind a local search and a human/agent decision to staged Lean source.

Only the trusted module under review is elaborated. Search hits are data.
"""

import argparse
import csv
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

LOCAL = "docs/proofs.tsv"
EXTERNAL = "docs/external-proofs.tsv"
MATH = ".lake/packages/mathlib/"


def git(*args):
    return subprocess.check_output(["git", *args])


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(obj):
    return digest(
        json.dumps(
            obj,
            sort_keys=True,
            ensure_ascii=False,
            allow_nan=False,
            separators=(",", ":"),
        ).encode()
    )


def require(ok, message):
    if not ok:
        raise ValueError(message)


def catalog(data):
    return list(csv.DictReader(io.StringIO(data.decode()), delimiter="\t"))


def math_revision(rev=""):
    deps = json.loads(git("show", rev + ":lake-manifest.json"))["packages"]
    return next(p["rev"] for p in deps if p["name"] == "mathlib")


def snapshot(path, base="HEAD", rev=""):
    if path == LOCAL:
        return git("show", base + ":" + LOCAL)
    if path == EXTERNAL:
        return git("show", rev + ":" + EXTERNAL)
    require(
        re.fullmatch(r"\.lake/packages/mathlib/Mathlib/(?:[\w']+/)*[\w']+\.lean", path),
        "Select a pinned Mathlib .lean file relative to the Bridge root",
    )
    return git("-C", MATH, "show", math_revision(rev) + ":" + path.removeprefix(MATH))


def summarize(report):
    require(
        report["verification_status"] == "unverified"
        and report["new_proof_authorized"] is False
        and report["truncated"] is False,
        "Expected unverified offline discovery. Narrow truncated results first.",
    )
    files = {}
    for entry in report["coverage"]:
        path = entry["source"]
        require(
            entry["files"] == 1 and path not in files, "Select distinct single files"
        )
        hits = [
            f"{c['line']} {c['name']}"
            for c in report["candidates"]
            if c["source"] == path
        ]
        require(len(hits) == entry["matches"], "Missing candidates")
        files[path] = {
            "coverage_sha256": entry["sha256"],
            "skipped": entry["unparsed_headers"],
            "hits": hits,
        }
    return files


def prepare(module, report):
    files = summarize(report)
    return {
        "base": git("rev-parse", "HEAD").decode().strip(),
        "source_sha256": digest(git("show", f":lean/{module}.lean")),
        "mathlib": math_revision(),
        "query": report["query"],
        "input_digest": report["input_digest"],
        "sources": files,
        "limitations": "",
        "decisions": {},
    }


def check_search(record, read):
    query = record["query"]
    require(
        canonical(query) == record["input_digest"]
        and any(query.get(k) for k in ("name", "terms", "goal")),
        "Missing or changed query",
    )
    files = record["sources"]
    require(
        {LOCAL, EXTERNAL} <= files.keys() and any(p.startswith(MATH) for p in files),
        "Search the previous catalog, indexed upstream and relevant Mathlib source",
    )
    candidates = {}
    for path, row in files.items():
        data = read(path)
        # Single-file search snapshots use the path relative to itself.
        require(
            row["coverage_sha256"] == digest(canonical([".", digest(data)]).encode()),
            f"Stale discovery for {path}",
        )
        if path in (LOCAL, EXTERNAL):
            valid = {f"{r['line']} {r['name']}" for r in catalog(data)}
        else:
            lines = data.decode().splitlines()
            valid = set()
            for hit in row["hits"]:
                line, name = hit.split(" ", 1)
                if 0 < int(line) <= len(lines) and name in lines[int(line) - 1]:
                    valid.add(hit)
        require(set(row["hits"]) <= valid, f"Unknown candidate in {path}")
        for hit in row["hits"]:
            candidates[f"{path}#{hit}"] = hit.split(" ", 1)[1]
    return candidates


def meaningful(value):
    return (
        isinstance(value, str)
        and len(value.strip()) >= 8
        and not re.search(r"TODO|TBD|待填|待補", value, re.I)
    )


def validate(record, source, needed, names, read):
    require(
        record["source_sha256"] == digest(source), "Review does not cover staged module"
    )
    candidates = check_search(record, read)
    require(
        meaningful(record["limitations"]),
        "Explain incomplete coverage and scope limits",
    )
    decisions = record["decisions"]
    require(
        decisions and needed <= decisions.keys() <= names,
        f"Review missing or unknown declaration. Required: {sorted(needed)}",
    )
    for name, item in decisions.items():
        require(
            item["action"] in {"adapt", "map", "extend", "retain"}
            and (name not in needed or item["action"] != "retain"),
            f"{name}: unsupported action",
        )
        require(
            item["candidate"] in candidates and candidates[item["candidate"]] != name,
            f"{name}: cite a distinct search hit to compare",
        )
        require(
            meaningful(item["comparison"]) and meaningful(item["gap"]),
            f"{name}: document the differing premises and remaining obligation",
        )


def replay(record, rev=""):
    """Run only an explicit, trusted standalone search script on frozen data."""
    require(
        "NSFORGE_SEARCH" in os.environ,
        "Set NSFORGE_SEARCH to the trusted plugin search.py",
    )
    script = Path(os.environ["NSFORGE_SEARCH"]).resolve(strict=True)
    base = record["base"]
    require(re.fullmatch("[0-9a-f]{40}", base), "Expected a pinned base")
    with tempfile.TemporaryDirectory() as directory:
        args = [sys.executable, "-I", "-S", str(script)]
        for path in record["sources"]:
            data = snapshot(path, base, rev)
            target = Path(directory) / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            args.extend(["--source", path])
        report = json.loads(
            subprocess.check_output(
                args,
                cwd=directory,
                input=json.dumps(record["query"]).encode(),
                timeout=45,
            )
        )
    require(
        report["input_digest"] == record["input_digest"]
        and summarize(report) == record["sources"],
        "Plugin search changed. Review the candidate diff",
    )
    print(
        f"Replay matched {report['total_matches']} candidates in {len(report['coverage'])} files"
    )


def historical(module):
    path = f"reviews/{module}.json"
    rev = git("log", "-1", "--format=%H", "HEAD", "--", path).decode().strip()
    require(rev, "No committed review")
    record = json.loads(git("show", rev + ":" + path))
    require(
        record["source_sha256"] == digest(git("show", rev + f":lean/{module}.lean")),
        "Historic source mismatch",
    )
    require(math_revision(rev) == record["mathlib"], "Historic Mathlib mismatch")
    replay(record, rev)


def inspect(module, source):
    code = source + b"\n" + Path("scripts/ReviewTypes.lean").read_bytes()
    proc = subprocess.run(
        ["lean", "-DautoImplicit=false", "--json", "--stdin"],
        input=code,
        capture_output=True,
        timeout=300,
    )
    rows = {}
    for line in proc.stdout.splitlines():
        msg = json.loads(line)
        if msg["severity"] == "error":
            raise ValueError(msg["data"][:500])
        if msg["data"].startswith("REUSE|"):
            row = json.loads(msg["data"][6:])
            name = row["name"].replace("_private._stdin.", "_private." + module + ".")
            rows[name] = row
    require(proc.returncode == 0, proc.stderr.decode()[:400])
    return rows


def gate(module):
    path = f"lean/{module}.lean"
    source = git("show", ":" + path)
    require(
        source == Path(path).read_bytes(), f"Stage the complete {path} before review"
    )
    rows = inspect(module, source)
    indexed = {
        r["name"] for r in catalog(git("show", ":" + LOCAL)) if r["module"] == module
    }
    require(rows or not indexed, f"{module}: missing review output")
    old = {r["name"] for r in catalog(snapshot(LOCAL)) if r["module"] == module}
    needed = rows.keys() - old
    findings = {n: r["flags"] for n, r in rows.items() if r["flags"]}
    for n, flags in findings.items():
        print(f"{module}.{n}: {flags}")
    require(
        not needed.intersection(findings),
        "New theorem repeats a premise or local theorem type",
    )
    review = f"reviews/{module}.json"
    changed = git("diff", "--cached", "--name-only", "--", review)
    if needed or changed:
        require(
            changed and Path(review).is_file(),
            f"Stage {review} for {sorted(needed)}. See docs/reuse-review.md",
        )
        record = json.loads(git("show", ":" + review))
        require(
            record["base"] == git("rev-parse", "HEAD").decode().strip(),
            "Refresh review against HEAD",
        )
        require(record["mathlib"] == math_revision(), "Mathlib revision changed")
        validate(record, source, needed, rows.keys(), snapshot)
        if "NSFORGE_SEARCH" in os.environ:
            replay(record)
    print(
        f"{module}: reviewed {len(rows)} types, {len(needed)} new names, {len(findings)} flags"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", type=str)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--replay", action="store_true")
    mode.add_argument(
        "--prepare", action="store_true", help="read discovery JSON from stdin"
    )
    args = parser.parse_args()
    try:
        require(
            re.fullmatch(r"[A-Za-z0-9_]+", args.module), "Expected a Bridge module name"
        )
        if args.replay:
            historical(args.module)
        elif args.prepare:
            print(
                json.dumps(
                    prepare(args.module, json.load(sys.stdin)),
                    ensure_ascii=False,
                    indent=2,
                )
            )
        else:
            gate(args.module)
    except (ValueError, KeyError, TypeError, subprocess.CalledProcessError) as err:
        sys.exit(f"Proof review failed: {err}")
