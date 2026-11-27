# Upgrading & Deprecation Policy

`schur-clifford-frontier` follows Semantic Versioning (`MAJOR.MINOR.PATCH`),
anchored in the single source of truth `VERSION`.

## Version Guarantees

- **Patch releases (`1.0.x`):** Documentation clarifications, CI/tooling updates,
  or non-breaking additions to tests that preserve every public Lean theorem
  signature in `lean/Challenge.lean` and `lean/PalomarChallenge.lean` and keep
  the golden canonical digest (`ba16da522768c0c25e89c77dd0874a5025d85f8640dcbc7d674d05aacb6c8439`)
  unchanged.
- **Minor releases (`1.x.0`):** Backward-compatible new theorems, additional
  native verification targets, or expanded benchmark codes without weakening
  existing theorem statements.
- **Major releases (`x.0.0`):** Breaking schema changes to `data/canonical_certificates.json`,
  Lean toolchain major upgrades that alter `PalomarChallenge.lean` module APIs,
  or theorem revisions (always documented in `ERRATA.md` and `CHANGELOG.md`).

## Upgrading to `1.0.0`

`1.0.0` is the initial archival release. No migration from earlier versions is
required.
