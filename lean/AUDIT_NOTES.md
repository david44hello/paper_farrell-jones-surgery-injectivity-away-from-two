# Audit notes

- All 29 mapped declarations depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`); zero custom axioms are declared.
- External results and unformalized analytic/topological components of the paper enter as explicit named hypothesis structures (eight top-level structures and three nested transfer/clutching structures) in `FarrellJonesAwayFrom2/Defs/SpectraAndAssembly.lean` (see `WHAT_TO_READ.md` for the separation between direct outside citations and paper-internal unformalized inputs).
- Attribution note: `GuFormTransferData` isolates Gu's December 19, 2026 revision (`2612.04025v2`, Theorem 1.4) as the per-form integral Witt-group transfer identity (display (2)) in integral `L_0(B)`, distinct from Gu's rational Lemma 3.2.
- Integral clutching (`Lemma 3.2`, unmapped row in `CLAIM_MAP.tsv`): the algebraic and combinatorial steps of Section 3.2 are proved unconditionally in Lean; the full analytic homotopy construction producing `p` over `C(Σ, B)` with displays (3)–(4) remains unformalized, and `ClutchingFormData` consumes only the localized image of display (4) in `L_0(C(Σ, B))[1/2]`.
- Section 6 tests: `finite_isotropy_counterexample` and `integral_completion_not_surjective` formalize the abstract implications from direct theorem binders for the embedding/vanishing and parity/Hopf hypotheses; the concrete spectral-sequence, Fourier, factoriality, and vector-bundle realizations remain external.
- Abstract consistency witnesses: `FarrellJonesAwayFrom2/Proofs/NonVacuity.lean` inhabits the eight top-level input structures and their nested data over `RatMatCat` (including a non-epic `alpha` and a nonzero order-2 `t_f`); these are abstract consistency checks, not analytic realizations.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
