"""Small negative and positive controls for the local pre-commit gate."""

import unittest
from unittest.mock import patch

import review_proofs

from review_proofs import (
    EXTERNAL,
    LOCAL,
    MATH,
    canonical,
    digest,
    inspect,
    prepare,
    validate,
)


class ReviewTest(unittest.TestCase):
    def test_elaborated_types(self):
        rows = inspect(
            "Fixture",
            b"""import Lean
def Wrap (p : Prop) := p
theorem repeats (p : Prop) (h : p) : Wrap p := h
theorem first (x : Nat) : x = x := rfl
theorem again (renamed : Nat) : renamed = renamed := rfl
theorem other : True := True.intro
""",
        )
        self.assertIn("premise", rows["repeats"]["flags"])
        self.assertIn("duplicate:first", rows["again"]["flags"])
        self.assertEqual(rows["other"]["flags"], [])

    def test_review_staleness_and_omissions(self):
        table = b"topic\tmodule\tline\tname\tstatus\taxioms\nPK\tM\t5\told\tchecked\t\n"
        files = {
            LOCAL: table,
            EXTERNAL: table,
            MATH + "Mathlib/File.lean": b"lemma x : True := trivial",
        }
        decision = {
            "action": "map",
            "candidate": LOCAL + "#5 old",
            "comparison": "Different initial data",
            "gap": "Map scaled variables",
        }
        query = {"terms": ["old"]}
        record = {
            "query": query,
            "input_digest": canonical(query),
            "source_sha256": digest(b"staged"),
            "limitations": "One targeted file only",
            "decisions": {"new": decision},
            "sources": {
                p: {
                    "coverage_sha256": digest(canonical([".", digest(data)]).encode()),
                    "hits": ["5 old"] if p == LOCAL else [],
                }
                for p, data in files.items()
            },
        }

        def check(r):
            validate(r, b"staged", {"new"}, {"new"}, files.__getitem__)

        check(record)
        for change in (
            {"source_sha256": "stale"},
            {"decisions": {}},
            {"query": {}},
            {"limitations": "TODO"},
            {"sources": {}},
            {"decisions": {"new": dict(decision, candidate=LOCAL + "#8 invent")}},
            {"decisions": {"new": dict(decision, action="retain")}},
        ):
            with self.assertRaises(ValueError):
                check(record | change)
        files[EXTERNAL] += b"\n"
        with self.assertRaisesRegex(ValueError, "Stale discovery"):
            check(record)

    def test_missing_review_blocks_a_new_name_before_catalog_regeneration(self):
        # Simulate an index with an added declaration and no staged review.
        with (
            patch.object(review_proofs, "git", return_value=b""),
            patch.object(review_proofs.Path, "read_bytes", return_value=b""),
            patch.object(
                review_proofs, "inspect", return_value={"New.claim": {"flags": []}}
            ),
        ):
            with self.assertRaisesRegex(ValueError, "Stage reviews/New.json"):
                review_proofs.gate("New")

    def test_truncated_discovery(self):
        with self.assertRaisesRegex(ValueError, "truncated"):
            prepare(
                "Demo",
                {
                    "verification_status": "unverified",
                    "new_proof_authorized": False,
                    "truncated": True,
                },
            )


if __name__ == "__main__":
    unittest.main()
