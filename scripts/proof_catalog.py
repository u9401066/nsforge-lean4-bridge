"""Index explicit Lean theorem/lemma declarations against source-bound compiler reports."""

import argparse
from collections import Counter, defaultdict
import json
import re
import sys

from check_proofs import CACHE, ROOT, STANDARD, context, digest

DOCS = ROOT / "docs"
DECL = re.compile(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+([^\s(:]+)")


def inventory(required=None):
    topics = json.loads((DOCS / "proof-topics.json").read_text())
    paths = {p.stem: p for p in (ROOT / "lean").glob("*.lean")}
    roots = re.findall(r"`(\w+)", (ROOT / "lakefile.lean").read_text().split("roots :=")[1])
    for label, names in [("Lake", roots), ("topics", sum(topics.values(), []))]:
        if sorted(names) != sorted(paths):
            raise ValueError(f"{label}: missing {set(paths)-set(names)}, extra {set(names)-set(paths)}, "
                             f"repeated {[n for n,c in Counter(names).items() if c>1]}")

    if required is not None and (not required or not required <= paths.keys()):
        raise ValueError("Specify known Lean modules for scoped validation")
    fingerprint = context()
    pending = []
    by_name = defaultdict(list)
    counts = Counter()
    table = ["topic\tmodule\tline\tname\tstatus\taxioms"]
    sections = []
    issues = []
    sources = [f"Audit context SHA-256: {fingerprint}", ""]
    for topic, modules in topics.items():
        sections += [f"## {topic}", "", "| Module | Checked / declared | Source SHA-256 |",
                     "|---|---:|---|"]
        for name in sorted(modules):
            path = paths[name]
            source = path.read_bytes()
            sha = digest(source)
            report = CACHE / (name + ".json")
            data = json.loads(report.read_text()) if report.exists() else {}
            if data.get("context") != fingerprint or data.get("source") != sha:
                if required is None or name in required:
                    raise ValueError(f"{name}: missing or stale report. Recheck this module.")
                # Keep source names discoverable, without attributing any axioms or
                # namespace resolution to an unavailable compiler report.
                pending.append(name)
                total = 0
                for line, text in enumerate(source.decode().splitlines(), 1):
                    if match := DECL.match(text):
                        total += 1
                        table.append(f'{topic}\t{name}\t{line}\t{match[1]}\tpending\t""')
                counts["pending"] += total
                sections.append(f"| [{name}](../lean/{name}.lean) | pending / {total} | `{sha}` |")
                continue
            if data["errors"]:
                issues.append(f"{name}: {data['errors'][0][:250]}")
            # Lean generates theorem-valued projections for Prop fields. Restrict
            # the public inventory to explicit source commands at the reported line.
            matches = {(p["line"], p["name"].split(".")[-1]): p for p in data["proofs"]}
            total = passed = 0
            for line, text in enumerate(source.decode().splitlines(), 1):
                match = DECL.match(text)
                if not match:
                    continue
                total += 1
                short = match[1].split(".")[-1]
                proof = matches.get((line, short))
                qualified = proof["name"] if proof else match[1]
                axioms = proof["axioms"] if proof else []
                if data["errors"]:
                    status = "module_failed"
                elif not proof:
                    status = "unmatched"
                elif set(axioms) - STANDARD:
                    status = "review_axioms"
                else:
                    status = "checked"
                    passed += 1
                counts[status] += 1
                if status != "checked":
                    issues.append(f"{name}:{line} {qualified} {status}")
                if not qualified.startswith("_private."):
                    by_name[qualified].append(name)
                # Quote an empty last field so TSV readers see an empty axiom list.
                axiom_field = ",".join(axioms) or '""'
                table.append(f"{topic}\t{name}\t{line}\t{qualified}\t{status}\t{axiom_field}")
            if not total and name != "Layer1Index":
                issues.append(f"{name}: no explicit declarations indexed")
            sections.append(f"| [{name}](../lean/{name}.lean) | {passed} / {total} | `{sha}` |")
        sections.append("")
    duplicates = [f"- `{name}` · {', '.join(modules)}"
                  for name, modules in sorted(by_name.items()) if len(modules)>1]
    md = ["# Lean 證明清冊", "",
          f"Lean {(ROOT / 'lean-toolchain').read_text().strip().split(':v')[-1]}。"
          f"{len(paths) - len(pending)} / {len(paths)} 個模組有當前報告，"
          f"{counts['checked']} 項已驗，{counts['pending']} 項待驗。",
          "", "pending 僅列原始碼短名，未取得當前工具鏈的證明報告。"
          "重名分析只包含已有報告的模組。",
          "", "[逐條清單](proofs.tsv) · [缺口、判準與重驗](proof-gaps.md)", "",
          "逐檔檢查。數量包含 private 輔助定理，排除 Lean 自動產生的結構投影。"
          "通過表示在所列前提下成立。臨床適用性須另行審查。", "",
          (DOCS / "visuals/proof-catalog.md.inc").read_text(encoding="utf-8").rstrip(),
          "",
          *sources, *sections, f"## 跨模組同名宣告（{len(duplicates)} 組）", "",
          "以模組與宣告全名共同定位。以下是共同匯入時的名稱衝突候選，未判定命題等價。", "",
          *(duplicates or ["無"])]
    return {"proof-catalog.md": md, "proofs.tsv": table}, issues


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--require", nargs="+", help="require current reports for these modules, mark missing others pending")
    args = parser.parse_args()
    outputs, issues = inventory(set(args.require) if args.require else None)
    for name, lines in outputs.items():
        path = DOCS / name
        content = "\n".join(lines) + "\n"
        if args.check:
            if not path.exists() or path.read_text() != content:
                issues.append(f"{name}: stale snapshot")
        else:
            path.write_text(content)
    print(outputs["proof-catalog.md"][2])
    for message in issues:
        print(message, file=sys.stderr)
    return int(bool(issues))


if __name__ == "__main__":
    sys.exit(main())
