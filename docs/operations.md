# Operations, Archival Backups, and Offsite Mirroring (`docs/operations.md`)

Although `schur-clifford-frontier` runs no persistent network service (`service: false`, `deployed: false`), its formal proofs, exact datasets, manuscript, and cryptographic timestamps require durable archival stewardship (Build Standard v1.2.0 `A35`).

## 1. Frozen Release Artifacts & Data Integrity

Every release freezes:
- `dist/Donahue_2026_schur_clifford_frontier.pdf` (AMS-LaTeX preprint)
- `dist/arxiv_submission.tar.gz` (clean-room self-contained TeX/BibTeX/PDF-figures source bundle)
- `data/canonical_certificates.json` and `data/MANIFEST.sha256`
- `MANIFEST.sha256`, `MANIFEST.sha256.tsr` (DigiCert RFC 3161), `MANIFEST.sha256.ots` (3-calendar Bitcoin OpenTimestamps), and `CHECKSUMS.sha256`

To re-verify all hashes and timestamps locally:
```bash
python scripts/generate_manifests.py
python scripts/stamp_timestamps.py --verify --negative-test
```

## 2. Offline Git Bundle Backup & Offsite Mirror Procedure

Create a complete self-contained archival git bundle (all commits, branches, and tags) for cold/offsite storage:
```bash
git bundle create ../schur-clifford-frontier-v1.0.0.bundle --all
git bundle verify ../schur-clifford-frontier-v1.0.0.bundle
```

Offsite mirroring targets:
1. **Primary Remote:** `https://github.com/0thernes/schur-clifford-frontier`
2. **Master Archive Submodule Mirror:** Pinned commit + frozen PDF + SHA-256 ledger mirrored inside `https://github.com/0thernes/0thernes-research-archive`
3. **Software Heritage Long-Term Archival Mirror:** Triggered via Save Code Now (`https://archive.softwareheritage.org/save/`) when available without CAPTCHA/PoW gating, or manually queued by the author.
4. **Local Cold Backup:** ReFS Dev Drive working copy plus periodic `git bundle` snapshot mirrored to external SSD storage.
