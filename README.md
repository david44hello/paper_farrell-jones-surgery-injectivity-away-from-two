# Farrell-Jones Surgery Injectivity Proven for Every Discrete Group Away from Two

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**MathPreprints:** [mathpreprints.org/NSJYZ.JWSLA](https://mathpreprints.org/NSJYZ.JWSLA)  
**Version:** `v3` (First version: December 20, 2026 UTC; This version: December 24, 2026, 14:00 UTC; mathematics unchanged since `v1`)  
**Preprint:** [Zenodo (`v3`): 10.5281/zenodo.25603144](https://doi.org/10.5281/zenodo.25603144) · [Zenodo (`v2`): 10.5281/zenodo.25448794](https://doi.org/10.5281/zenodo.25448794) · [Zenodo (`v1`): 10.5281/zenodo.25437534](https://doi.org/10.5281/zenodo.25437534) · [Latest version (Zenodo): 10.5281/zenodo.25437533](https://doi.org/10.5281/zenodo.25437533)  
**GitHub release tags:** [`v3`](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/tree/v3) · [`v2`](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/tree/v2) · [`v1`](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/tree/v1) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/tree/main/timestamps)

[Read the v3 paper](paper/farrell_jones_surgery_injectivity_away_from_two_v3.pdf) · [v3 LaTeX source](paper/farrell_jones_surgery_injectivity_away_from_two_v3.tex)

## Summary

For every discrete group G, the quadratic surgery assembly map from the family of virtually cyclic subgroups to the L-theory of ℤG admits a spectrum retraction after inverting 2; assembly followed by change of scalars to the real Banach group algebra ℓ¹(G, ℝ) is an equivalence at this localization. We also prove the completed comparison over the family of finite subgroups for ℓ¹ crossed products with arbitrary real or complex G-C*-algebra coefficients. The proof uses Gu's integral Hermitian transfer (December 19, 2026 revision, `2612.04025v2`, Theorem 1.4); we identify the Bott multiplier away from 2, establish the clutching identity integrally, and keep the entire finite-subgroup diagram through real descent. For torsion-free groups this gives split injectivity on periodic L-homology of BG, including odd torsion, and implies that the normal invariant of an orientation-preserving homotopy equivalence of closed connected oriented aspherical topological manifolds of dimension at least five has 2-primary order.

## Lean 4 Formalization (Partial; Full Formalization Forthcoming)

The existing partial Lean 4.35.0 formalization preserved in [`lean/`](lean/) (unchanged from tag `v2`) contains 16 unconditional proofs of the paper's algebraic, combinatorial, and localization core, 11 conditional deductions stated for an abstract category in which the L-theory spectra and the assembly map are given data (covering all six parts of Theorems 1.1–1.2 and Corollary 1.3), and 2 abstract Section 6 implication statements. External citations and roughly twenty steps of the paper itself (analytic, transport, equivariant KK-theoretic, homotopy-colimit, surgery-theoretic, and concrete Section 6 inputs) enter as explicit hypotheses rather than formalized proofs; full Lean formalization is forthcoming. See [`lean/README.md`](lean/README.md) for the exact breakdown.

## What is in this repository

- `paper/farrell_jones_surgery_injectivity_away_from_two_v3.pdf` — Version v3 preprint (12 pages, US Letter)
- `paper/farrell_jones_surgery_injectivity_away_from_two_v3.tex` — Standalone LaTeX source (`amsart`) for version v3
- `lean/` — Partial Lean 4.35.0 formalization preserved from `v2` ([`lean/README.md`](lean/README.md))
- `comparator/` — Independent `lake comparator` challenge file and configuration
- `timestamps/` — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)
- `LICENSE` / `LICENSE-APACHE` — Dual-scope rights (`paper/`: All rights reserved; `lean/` and `comparator/`: Apache License 2.0)
- `NOTICE` — Rights notice

## Rights

- `paper/farrell_jones_surgery_injectivity_away_from_two_v3.pdf` and `paper/farrell_jones_surgery_injectivity_away_from_two_v3.tex`: All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [LICENSE-APACHE](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 03:45:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980874** (`2026-12-20 04:17:55 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/blob/main/timestamps/v2/SHA256SUMS.txt) (31 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 11:41:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980919** (`2026-12-20 11:50:14 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 14:00:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981442** (`2026-12-24 14:24:01 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
