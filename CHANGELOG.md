# Changelog

## Unreleased

- Align the citation and package version fields with the published archival tag and pin its exact source revision. The [release evidence](RELEASE_EVIDENCE.md) separates subsequent edits from the old deposit.
- Add a complete tracked-file check and enforce live Lean dependency reports in the existing workflow. Preserve the proof and manuscript bytes.

## [1.0.1] - 2026-12-16

- The [GitHub archival release](https://github.com/0thernes/erdos142-slicerank-behrend-keleti/releases/tag/v1.0.1) points to [7139d8d236](https://github.com/0thernes/erdos142-slicerank-behrend-keleti/tree/7139d8d236585b6cef01bcbb76200bdb14859771). This entry records its publication date in UTC.

## [1.0.0] - 2026-12-15
### Added
- Complete zero-Mathlib Lean 4.35.0 formalization (`SliceRankBehrendChasm`) resolving Anomalies #03, #06, #07, and #19 (High-Strangeness Frontier of Erdős Problem #142).
- Multi-kernel verification (`lean`, `leanchecker --fresh`, `leanexport` + `nanoda_bin` Rust kernel) and live negative tamper test.
- Independent non-Lean verification oracle (`python3 scripts/verify_slicerank_behrend.py`).
- Publication-grade AMS-LaTeX preprint (`paper/main.tex`), frozen PDF (`dist/Donahue_2026_SliceRank_Behrend_Keleti.pdf`), and clean arXiv tarball (`dist/arxiv_submission.tar.gz`).
- Palomar v0.4 bundle (`lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`) and Build Standard v1.2.0 metadata.
