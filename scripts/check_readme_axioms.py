# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verify that the verbatim `#print axioms` block in README.md matches results/lean_axioms.txt
byte-for-byte (Playbook v1.3 Gold Standard Checklist Item #4) and contains zero forbidden axioms.
"""

from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
README = ROOT / "README.md"
AXIOMS = ROOT / "results" / "lean_axioms.txt"
FORBIDDEN = ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "_native", "warning:", "error:")


def main() -> int:
    if not AXIOMS.exists():
        print(f"ERROR: Missing {AXIOMS}", file=sys.stderr)
        return 1
    if not README.exists():
        print(f"ERROR: Missing {README}", file=sys.stderr)
        return 1

    expected = AXIOMS.read_text(encoding="utf-8").replace("\r\n", "\n").strip()
    for bad in FORBIDDEN:
        if bad in expected:
            print(f"ERROR: Forbidden token {bad!r} found in results/lean_axioms.txt", file=sys.stderr)
            return 1

    readme_txt = README.read_text(encoding="utf-8").replace("\r\n", "\n")
    m = re.search(
        r"<!-- BEGIN_LEAN_AXIOMS -->\s*```text\n(.*?)\n```\s*<!-- END_LEAN_AXIOMS -->",
        readme_txt,
        re.S,
    )
    if not m:
        print("ERROR: Could not locate <!-- BEGIN_LEAN_AXIOMS --> ... <!-- END_LEAN_AXIOMS --> block in README.md", file=sys.stderr)
        return 1

    observed = m.group(1).strip()
    if observed != expected:
        print("ERROR: README.md verbatim #print axioms block drifted from results/lean_axioms.txt!", file=sys.stderr)
        return 1

    lines = [ln for ln in expected.splitlines() if "depends on axioms:" in ln or "does not depend on any axioms" in ln]
    print(f"OK: README.md #print axioms block matches results/lean_axioms.txt byte-for-byte ({len(lines)} theorems audited, zero forbidden axioms).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
