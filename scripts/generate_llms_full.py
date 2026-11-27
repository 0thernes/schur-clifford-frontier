# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate llms-full.txt by concatenating key architectural, formal, and claims documentation."""

from __future__ import annotations

import pathlib

ROOT = pathlib.Path(__file__).resolve().parents[1]
SECTIONS = [
    "README.md",
    "AGENTS.md",
    "CLAIMS.md",
    "LIMITATIONS.md",
    "REPLICATION.md",
    "formalization.yaml",
    "docs/architecture.md",
    "docs/verification.md",
    "docs/statement-fidelity.md",
    "docs/threat-model.md",
    "docs/glossary.md",
    "docs/faq.md",
    "results/lean_axioms.txt",
]


def main() -> int:
    chunks: list[str] = [
        "# schur-clifford-frontier — Full LLM Context Bundle\n",
        "Repository: https://github.com/0thernes/schur-clifford-frontier\n",
        "Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)\n",
    ]
    for rel in SECTIONS:
        p = ROOT / rel
        if p.exists():
            chunks.append(f"\n\n================================================================================\nFILE: {rel}\n================================================================================\n\n")
            chunks.append(p.read_text(encoding="utf-8", errors="replace").replace("\r\n", "\n"))
    out = ROOT / "llms-full.txt"
    out.write_text("".join(chunks), encoding="utf-8", newline="\n")
    print(f"Wrote llms-full.txt ({out.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
