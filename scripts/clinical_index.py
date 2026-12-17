"""Generate a human catalogue and a network-free search index from checked records."""

import argparse
import csv
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"


def rows(name):
    with (DOCS / name).open(encoding="utf-8") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def verify(path, expected):
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f"Review source and update provenance for {path.name}")


def build():
    sources = {r["repo"]: r for r in rows("external-sources.tsv")}
    origins = {}
    for lock in json.loads((DOCS / "upstream.lock.json").read_text()):
        repo = lock["repo"]
        if any(sources[repo][k] != lock[k] for k in ("commit", "license")):
            raise ValueError(f"Upstream revision or license changed for {repo}")
        verify(ROOT / "lean" / (lock["module"] + ".lean"), lock["local_sha256"])
        verify(
            ROOT / "licenses" / (repo.split("/")[1] + ".txt"), lock["license_sha256"]
        )
        origins[lock["module"]] = repo
    selected = {}
    for r in rows("proofs.tsv"):
        if r["status"] == "checked" and not r["name"].startswith("_private."):
            selected.setdefault(r["name"], []).append(r)
    candidates = rows("external-candidates.tsv")
    pages = [
        "# Clinical proof finder · 臨床命題索引",
        "",
        "依問題查找已驗的數學性質。先核對定理原文的型別、量詞與假設，再引用。"
        "右欄列出使用限制。下方另列未採用來源。",
        "",
        "[全部宣告](proof-catalog.md) · [逐項資料](clinical.jsonl) · [外部版本](upstream.lock.json)",
        "",
        (DOCS / "visuals/clinical.md.inc").read_text(encoding="utf-8").rstrip(),
        "",
        "| 主題 | 臨床問題 | 已檢查的 Lean 宣告 | 前提及限制 |",
        "|---|---|---|---|",
    ]
    records = []
    lean = (ROOT / "lean-toolchain").read_text().strip()
    mathlib = next(
        x["rev"]
        for x in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
        if x["name"] == "mathlib"
    )
    for row in rows("clinical-topics.tsv"):
        links = []
        for name in row["theorems"].split(","):
            if len(selected.get(name, [])) != 1:
                raise ValueError(f"Need a unique checked declaration for {name}")
            proof = selected[name][0]
            module = proof["module"]
            source = f"lean/{module}.lean"
            location = f"{source}#L{proof['line']}"
            links.append(f"[`{name}`](../{location})")
            records.append(
                {
                    "topic": row["topic"],
                    "question": row["question"],
                    "limitations": row["boundary"],
                    "name": name,
                    "source": location,
                    "status": "checked",
                    "lean": lean,
                    "mathlib_commit": mathlib,
                    "axioms": proof["axioms"].split(",") if proof["axioms"] else [],
                    "sha256": hashlib.sha256((ROOT / source).read_bytes()).hexdigest(),
                    "origin": origins.get(module, "project"),
                }
            )
        pages.append(
            f"| {row['topic']} | {row['question']} | {' · '.join(links)} | {row['boundary']} |"
        )
    pages += [
        "",
        "## 尚未採用的外部來源",
        "",
        "compare 表示待核對前提，其餘標記表示用途或授權待釐清。均未列為已驗。",
        "",
    ]
    for ref in candidates:
        if ref["disposition"] == "adapted":
            matches = [
                r
                for r in records
                if r["origin"] == ref["repo"]
                and r["name"].split(".")[-1] == ref["name"]
            ]
            if len(matches) != 1:
                raise ValueError(f"Missing adapted declaration for {ref['name']}")
            matches[0]["upstream"] = ref["url"]
        else:
            pages.append(
                f"- [{ref['repo']} · {ref['name']}]({ref['url']}) — {ref['disposition']}"
            )
            records.append(
                {
                    "status": "unverified",
                    "origin": ref["repo"],
                    "name": ref["name"],
                    "upstream": ref["url"],
                    "disposition": ref["disposition"],
                }
            )
    return {
        "clinical.md": "\n".join(pages) + "\n",
        "clinical.jsonl": "".join(
            json.dumps(row, ensure_ascii=False) + "\n" for row in records
        ),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    mode.add_argument(
        "--find", help="case-insensitive substring across curated records"
    )
    parser.add_argument("--status", choices=["checked", "unverified"])
    args = parser.parse_args()
    if args.find is not None:
        for line in (DOCS / "clinical.jsonl").read_text().splitlines():
            if args.find.casefold() in line.casefold() and (
                not args.status or json.loads(line)["status"] == args.status
            ):
                print(line)
        return
    for name, data in build().items():
        path = DOCS / name
        if args.write:
            path.write_text(data, encoding="utf-8")
        elif path.read_text(encoding="utf-8") != data:
            raise SystemExit(f"Outdated: {name}")


if __name__ == "__main__":
    main()
