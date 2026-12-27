# Farrell-Jones Surgery Injectivity Proven for Every Discrete Group Away from Two

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/NSJYZ.JWSLA  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25679946  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25437533

## Abstract

For every discrete group G, the quadratic surgery assembly map from the family of virtually cyclic subgroups to the L-theory of ZG admits a spectrum retraction after inverting 2. Assembly followed by change of scalars to the real Banach group algebra l^1(G, R) is an equivalence at this localization. We also prove the completed comparison over the family of finite subgroups for l^1 crossed products with arbitrary real or complex G-C*-algebra coefficients. The proof uses Gu's integral Hermitian transfer; we identify the Bott multiplier, establish the clutching identity integrally, and keep the entire finite-subgroup diagram through real descent. In particular, for torsion-free groups we obtain split injectivity on periodic L-homology of BG, including odd torsion. The normal invariant of an orientation-preserving homotopy equivalence of closed connected oriented aspherical topological manifolds of dimension at least five has 2-primary order.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/tree/main/lean

## Contents

- `paper/farrell_jones_surgery_injectivity_away_from_two_v4.pdf`: the paper (v4, 12 pages).
- `paper/farrell_jones_surgery_injectivity_away_from_two_v4.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 03:45:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980874** (`2026-12-20 04:17:55 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/blob/main/timestamps/v2/SHA256SUMS.txt) (31 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 11:41:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980919** (`2026-12-20 11:50:14 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 14:00:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981442** (`2026-12-24 14:24:01 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 09:00:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981820** (`2026-12-27 09:37:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
