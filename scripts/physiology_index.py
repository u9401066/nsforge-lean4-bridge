"""Index physiology notes and replay snippets. Never infer Lean audit status here."""

import argparse
from hashlib import sha256
from pathlib import Path
import re

DOCS = Path(__file__).resolve().parents[1] / "docs"
BATCHES = DOCS / "physiology"
INTRO = f"""# 生理模型預作清單

[數學問題與重用條件](physiology/topics.md) · [具名定理清冊](proofs.tsv) · [缺口](proof-gaps.md) · [批次 TSV](physiology/index.tsv)

依問題選一批，核對輸入版本、假設、單位和反例。具名定理須回查清冊的模組、宣告與狀態。匿名例數只計該頁 Lean 程式區塊內的 `example`，沒有程式區塊的批次仍可能引用定理。例數不表示已驗定理數或臨床有效性。

可用 `rg '尿|renal' docs/physiology/index.tsv` 搜尋，再讀取命中列的檔案。要重現歷史結果請依原文所列版本和命令操作。[分檔前原文](https://github.com/u9401066/nsforge-lean4-bridge/blob/52450a37ac29f0e99b5de5645cc6dcdac64d4dc0/docs/physiology-queue.md) 保留最初的行號。

{(DOCS / 'visuals/physiology-queue.md.inc').read_text(encoding='utf-8').rstrip()}

| 批次 | 問題與輸入 | 匿名例數 | 批內定位 |
|---|---|---:|---|
"""


def check_links(path, body):
    for url in re.findall(r"\]\(([^()\s]+)\)", body):
        if url.startswith(("https://", "http://")):
            continue
        name, _, fragment = url.partition("#")
        target = path.parent / name if name else path
        if not target.is_file():
            raise SystemExit(f"{path.name}: missing link {url}")
        if fragment and target.suffix == ".md" and fragment not in anchors(target.read_text(encoding="utf-8")):
            raise SystemExit(f"{path.name}: missing anchor {url}")


def anchors(body):
    return [h.lower().replace(" ", "-").replace("、", "")
            for h in re.findall(r"^#{2,6} (.+)$", body, re.M)]


def generate():
    topics = BATCHES / "topics.md"
    check_links(topics, topics.read_text(encoding="utf-8"))
    gaps = DOCS / "proof-gaps.md"
    for note in re.findall(r"\]\((physiology/[^)]+)\)", gaps.read_text(encoding="utf-8")):
        if not (DOCS / note).is_file():
            raise SystemExit(f"Missing physiology note in proof-gaps.md: {note}")
    rows = [INTRO]
    records = ["batch\ttopic\tanonymous_examples\tpath\tsha256\n"]
    seen = set()
    for number, path in enumerate(sorted(BATCHES.glob("[0-9]*.md")), 1):
        body = path.read_text(encoding="utf-8")
        key = f"{number:03}"
        prefix = f"# {key} · "
        header = body.splitlines()[0]
        if path.stem != key or not header.startswith(prefix) or any(c in header for c in "|\t[]"):
            raise SystemExit(f"Expected {key}.md starting with '{prefix}<topic>'")
        title = header[len(prefix):]
        check_links(path, body)
        headings = anchors(body)
        if not title or not headings or len(set(headings)) != len(headings) or seen.intersection(headings):
            raise SystemExit(f"{path.name}: require a topic and unique section anchors")
        seen.update(headings)
        if len(re.findall(r"^```", body, re.M)) % 2:
            raise SystemExit(f"{path.name}: unclosed code block")
        blocks = re.findall(r"^```lean\n(.*?)^```$", body, re.M | re.S)
        count = sum(len(re.findall(r"^\s*example\b", code, re.M)) for code in blocks)
        link = path.relative_to(DOCS).as_posix()
        digest = sha256(path.read_bytes()).hexdigest()
        records.append(f"{key}\t{title}\t{count}\tdocs/{link}\t{digest}\n")
        aliases = "".join(f'<a name="{anchor}"></a>' for anchor in headings)
        targets = [f"[{label}]({link}#{anchor})" for anchor in headings
                   for label in ("重播", "判讀") if anchor.endswith(label)]
        rows.append(f"| {aliases}{key} | [{title}]({link}) | {count} | {' · '.join(targets) or '見原文'} |\n")
    return {DOCS / "physiology-queue.md": "".join(rows), BATCHES / "index.tsv": "".join(records)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the Markdown and TSV indexes")
    options = parser.parse_args()
    for output, expected in generate().items():
        if options.write:
            output.write_text(expected, encoding="utf-8")
        elif not output.exists() or output.read_text(encoding="utf-8") != expected:
            raise SystemExit(f"Refresh {output.name} with python3 scripts/physiology_index.py --write")
