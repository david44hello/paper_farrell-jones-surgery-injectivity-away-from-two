# Farrell-Jones Surgery Injectivity Proven for Every Discrete Group Away from Two

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 20, 2026 UTC; mathematics unchanged since `v1`; Lean 4 formalization added)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25448794](https://doi.org/10.5281/zenodo.25448794) · [Zenodo (`v1`): 10.5281/zenodo.25437534](https://doi.org/10.5281/zenodo.25437534) · [Latest version (Zenodo): 10.5281/zenodo.25437533](https://doi.org/10.5281/zenodo.25437533)  
**GitHub release tags:** [`v2`](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/tree/v2) · [`v1`](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/tree/v1) · **Lean 4 formalization:** [lean/](lean/) ([guide](lean/WHAT_TO_READ.md)) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/tree/main/timestamps)

[Read the v2 paper](paper/farrell_jones_surgery_injectivity_away_from_two_v2.pdf) · [v2 LaTeX source](paper/farrell_jones_surgery_injectivity_away_from_two_v2.tex)

## Summary

For every discrete group G, the quadratic surgery assembly map from the family of virtually cyclic subgroups to the L-theory of ℤG admits a spectrum retraction after inverting 2; assembly followed by change of scalars to the real Banach group algebra ℓ¹(G, ℝ) is an equivalence at this localization. We also prove the completed comparison over the family of finite subgroups for ℓ¹ crossed products with arbitrary real or complex G-C*-algebra coefficients. The proof uses Gu's integral Hermitian transfer (December 19, 2026 revision, `2612.04025v2`, Theorem 1.4); we identify the Bott multiplier away from 2, establish the clutching identity integrally, and keep the entire finite-subgroup diagram through real descent. For torsion-free groups this gives split injectivity on periodic L-homology of BG, including odd torsion, and implies that the normal invariant of an orientation-preserving homotopy equivalence of closed connected oriented aspherical topological manifolds of dimension at least five has 2-primary order.

## What is in this repository

- `paper/farrell_jones_surgery_injectivity_away_from_two_v2.pdf` — Version v2 preprint (12 pages, US Letter)
- `paper/farrell_jones_surgery_injectivity_away_from_two_v2.tex` — Standalone LaTeX source (`amsart`) for version v2
- `lean/` — Lean 4.35.0 formalizations of abstract conditional deductions of the main theorems, propositions, lemmas, and corollaries of the paper, abstract implication forms of the two Section 6 obstruction tests, and 16 unconditional proofs of the paper's algebraic, combinatorial, and localization core, with explicit interfaces for analytic, equivariant KK-theoretic, homotopy-colimit, and surgery-theoretic inputs outside Mathlib ([guide](lean/WHAT_TO_READ.md))
- `comparator/` — Independent `lake comparator` challenge file and configuration
- `timestamps/` — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)
- `LICENSE` — Apache License 2.0 (applies to `lean/` and `comparator/`)
- `NOTICE` — Rights notice

## Rights

- `paper/farrell_jones_surgery_injectivity_away_from_two_v2.pdf` and `paper/farrell_jones_surgery_injectivity_away_from_two_v2.tex`: All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 03:45:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980874** (`2026-12-20 04:17:55 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (31 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 11:41:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980919** (`2026-12-20 11:50:14 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
