"""Export reviewed comparison candidates for offline nsforge proof-search."""

import argparse
import csv
import re
import subprocess
import sys
from pathlib import Path

DOCS = Path(__file__).resolve().parents[1] / "docs"


def rows(filename):
    with (DOCS / filename).open(encoding="utf-8") as handle:
        return list(csv.DictReader(handle, delimiter="\t"))


def export(checkouts=None):
    commits = {r["repo"]: r["commit"] for r in rows("external-sources.tsv")}
    seen = set()
    for entry in rows("external-candidates.tsv"):
        repo, name = entry["repo"], entry["name"]
        rev = commits[repo]
        prefix = f"https://github.com/{repo}/blob/{rev}/"
        path, _, line = entry["url"].removeprefix(prefix).partition("#L")
        if not (
            re.fullmatch(r"[\w.-]+/[\w.-]+", repo)
            and ".." not in repo
            and re.fullmatch("[a-f0-9]{40}", rev)
            and entry["url"].startswith(prefix)
            and path.endswith(".lean")
            and line.isdigit()
            and int(line) > 0
            and (repo, name) not in seen
        ):
            raise ValueError(entry)
        seen.add((repo, name))
        if checkouts is not None:
            source = subprocess.check_output(
                ["git", "-C", checkouts / repo, "show", f"{rev}:{path}"],
                encoding="utf-8",
            )
            if not re.search(
                rf"\b(?:theorem|lemma)\s+{re.escape(name)}(?:\s|$)",
                source.splitlines()[int(line) - 1],
            ):
                raise ValueError(f"declaration moved: {entry['url']}")
        if entry["disposition"] == "compare":
            yield (repo, f"{repo}@{rev}/{path}", line, name, "unverified", "")
        elif entry["disposition"] not in {
            "adapted",
            "administrative",
            "license-review",
            "exploratory",
        }:
            raise ValueError(entry)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--checkouts",
        type=Path,
        help="optional local owner/repo trees at pinned commits",
    )
    entries = list(export(parser.parse_args().checkouts))
    writer = csv.writer(sys.stdout, quoting=csv.QUOTE_ALL, delimiter="\t", lineterminator="\n")
    writer.writerow(["topic", "module", "line", "name", "status", "axioms"])
    writer.writerows(entries)
