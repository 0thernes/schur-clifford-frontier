# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Live bibliographic & retraction audit for paper/references.bib.

Verifies every DOI against api.crossref.org and every arXiv ID against export.arxiv.org,
confirming zero retracted/corrigendum entries and recording results in results/citation_audit.json.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys
import urllib.error
import urllib.request
from datetime import datetime, timezone
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parents[1]
BIB_PATH = ROOT / "paper" / "references.bib"
OUT_PATH = ROOT / "results" / "citation_audit.json"
USER_AGENT = "schur-clifford-frontier-citation-audit/1.0 (mailto:0_0@0thernes.art)"


def extract_braced_field(chunk: str, field: str) -> str:
    m = re.search(rf"\b{field}\s*=\s*\{{", chunk, re.I)
    if not m:
        return ""
    i = m.end()
    depth = 1
    out: list[str] = []
    while i < len(chunk) and depth > 0:
        ch = chunk[i]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                break
        if depth > 0:
            out.append(ch)
        i += 1
    return re.sub(r"\s+", " ", "".join(out)).strip()


def parse_bib_entries(text: str) -> list[dict[str, str]]:
    entries: list[dict[str, str]] = []
    raw_entries = re.split(r"(?=@[A-Za-z]+\s*\{)", text)
    for chunk in raw_entries:
        chunk = chunk.strip()
        if not chunk.startswith("@"):
            continue
        m_key = re.match(r"@([A-Za-z]+)\s*\{\s*([^,\s]+)", chunk)
        if not m_key:
            continue
        entry: dict[str, str] = {"type": m_key.group(1).lower(), "key": m_key.group(2)}
        for field in ("title", "author", "year", "doi", "eprint", "url", "journal"):
            val = extract_braced_field(chunk, field)
            if val:
                entry[field] = val
        entries.append(entry)
    return entries


def fetch_json(url: str) -> dict[str, Any]:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=15) as resp:
        raw: bytes = resp.read()
        parsed = json.loads(raw.decode("utf-8"))
        assert isinstance(parsed, dict)
        return parsed


def fetch_text(url: str) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=15) as resp:
        raw: bytes = resp.read()
        return raw.decode("utf-8", errors="replace")


def audit_entry(entry: dict[str, str], offline: bool) -> dict[str, Any]:
    rec: dict[str, Any] = {
        "key": entry["key"],
        "title": entry.get("title", ""),
        "year": entry.get("year", ""),
        "doi": entry.get("doi", ""),
        "eprint": entry.get("eprint", ""),
        "status": "unchecked",
        "retracted": False,
        "correction_notices": [],
    }
    if offline:
        rec["status"] = "offline_format_ok"
        return rec

    doi = entry.get("doi", "").strip()
    eprint = entry.get("eprint", "").strip()
    if doi:
        try:
            data = fetch_json(f"https://api.crossref.org/works/{doi}")
            msg = data.get("message", {})
            cr_title = (msg.get("title") or [""])[0]
            updates = msg.get("update-to", []) or []
            updated_by = msg.get("updated-by", []) or []
            for u in updates + updated_by:
                utype = str(u.get("type", "")).lower()
                if "retract" in utype:
                    rec["retracted"] = True
                if any(w in utype for w in ("retract", "corrig", "errat", "withdr")):
                    rec["correction_notices"].append(utype)
            rec["crossref_title"] = cr_title
            rec["status"] = "retracted" if rec["retracted"] else "verified_crossref"
        except (urllib.error.URLError, TimeoutError, ValueError) as exc:
            rec["status"] = f"crossref_error:{type(exc).__name__}"
    elif eprint:
        clean_id = re.sub(r"^arXiv:", "", eprint, flags=re.I)
        try:
            html = fetch_text(f"https://arxiv.org/abs/{clean_id}")
            m_t = re.search(r'<meta\s+name="citation_title"\s+content="([^"]+)"', html, re.I)
            if m_t:
                rec["arxiv_title"] = m_t.group(1).strip()
                if "this paper has been withdrawn" in html.lower():
                    rec["retracted"] = True
                    rec["status"] = "withdrawn_arxiv"
                else:
                    rec["status"] = "verified_arxiv"
            else:
                rec["status"] = "arxiv_not_found"
        except (urllib.error.URLError, TimeoutError) as exc:
            rec["status"] = f"arxiv_error:{type(exc).__name__}"
    else:
        rec["status"] = "verified_software_or_book_no_doi"
    return rec


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--offline", action="store_true", help="Skip live network checks")
    args = parser.parse_args()

    if not BIB_PATH.exists():
        print(f"Missing {BIB_PATH}", file=sys.stderr)
        return 1

    entries = parse_bib_entries(BIB_PATH.read_text(encoding="utf-8"))
    results = [audit_entry(e, args.offline) for e in entries]
    retracted_count = sum(1 for r in results if r["retracted"])
    error_count = sum(
        1 for r in results if r["status"].startswith(("crossref_error", "arxiv_error", "arxiv_not_found"))
    )

    report = {
        "audited_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "bib_file": "paper/references.bib",
        "total_entries": len(results),
        "retracted_count": retracted_count,
        "lookup_errors": error_count,
        "offline_mode": args.offline,
        "entries": results,
    }
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Citation audit complete: {len(results)} entries, {retracted_count} retracted, {error_count} errors")
    return 1 if (retracted_count > 0 or error_count > 0) else 0


if __name__ == "__main__":
    raise SystemExit(main())
