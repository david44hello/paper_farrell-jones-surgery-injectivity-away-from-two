# Guide to the Lean 4 formalization: Farrell–Jones Surgery Injectivity Proven for Every Discrete Group Away from Two

This directory accompanies *Farrell–Jones Surgery Injectivity Proven for Every Discrete Group Away from Two*.

## Summary of scope

The formalization contains **29 verified declarations** (zero custom axioms; Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound` only), split into two clearly separated layers:

1. **Concrete algebraic, combinatorial, and localization core (16 declarations, proved directly from Mathlib without paper-specific analytic inputs):**
   - Section 2: `projection_intertwiner_eq` (`w p = q w = q p` for idempotents `p, q`).
   - Section 3.2: `gu_column_inner_product` (`W^♯ W = 1`), `gu_proj_idempotent_and_selfadjoint` (`F^2 = F = F^♯` and `(2, 2)` block `(1 - s)(1 + s/2)^2`), `gu_unitary_defect_identity` (`1 - a^♯ a = 1 - a a^♯ = -(u^* - 1)(u - 1)(v^2 - v)`), `mass_gap_sum_eq_total` (`∑ Δ_j = ∑ z_j`), `mass_gap_pigeonhole` (`∃ j, Δ_{j+1}(z) ≥ 1/m = 20 δ`), and `strict_gap_atom_matching` (`S = g S'`).
   - Section 3.3: `finite_subset_stabilizer_finite` (`|leftStab S| ≤ |S|`) and `finite_tuple_stabilizer_finite` (`|tupleStab T| ≤ |T i₀|`).
   - Section 4.2: `corner_unitization_hom` (`(x, t) ↦ (f x + t(1 - e), t)` is a unital `*`-homomorphism commuting with augmentation) and `coset_cofinal_enlargement_and_stab` (finite enlargement hitting `(s₀, H)` in every orbit component and stabilizer identification `Stab_G(s₀, H) = Stab_H(s₀)`).
   - Section 5.1: `countable_subgroups_directed` (every countable subset generates a countable subgroup; any two countable subgroups lie in a common countable subgroup).
   - Section 5.2: `realify_star_ring_hom_and_double` (injective `*`-ring homomorphism `r(a + ib) = [[a, -b], [b, a]]` sending `(a, 0) ↦ diag(a, a)`) and `realification_two_sided_inverse` (`(1/2)(c_t ≫ asmb_ℂ^{-1} ≫ r_s)` is a two-sided inverse in any `2`-inverted preadditive category `TwoInvertedCategory` under naturality and doubling hypotheses).
   - Section 5.4: `localized_away_two_kernel_iff` (`x / 1 = 0` in `A[1/2]` iff `∃ k, 2^k • x = 0`).
   - Section 6.1: `odd_prime_two_is_unit_zmod` (`2` is a unit in `ℤ/pℤ` and `ℤ/pℤ` is nontrivial for odd prime `p`).

2. **Abstract conditional deductions (11 main/supporting declarations + 2 abstract Section 6 implications):**
   - **Theorems 1.1(a), 1.1(b), 1.1(c)** (`fj_composite_equiv`, `fj_split_injective`, `fj_torsion_free_novikov`), **Theorems 1.2(a), 1.2(b)** (`completed_assembly_complex`, `completed_assembly_real`), **Corollary 1.3** (`normal_invariant_two_primary`), **Lemmas 2.1, 2.2, 4.1** (`banach_ltheory_properties`, `kk_homological_extension`, `induction_assembly_equiv`), and **Propositions 3.1, 4.2** (`vanishing_finitely_generated`, `countable_separable_assembly_equiv`): formalized over the eight top-level input structures (and their three nested transfer/clutching structures `GuFormTransferData`, `ClutchingFormData`, and `VanishingDegZeroData`) in `Defs/SpectraAndAssembly.lean`.
   - **Section 6.1 and 6.2** (`finite_isotropy_counterexample`, `integral_completion_not_surjective`): formalized as abstract implications with direct theorem binders (not bundled structures) for the embedding/vanishing and parity/Hopf hypotheses; their concrete spectral-sequence, Fourier, factoriality, and vector-bundle realizations remain external.
   - **Lemma 3.2 (Integral clutching calculation, unmapped row in `CLAIM_MAP.tsv`, status `not formalized`):** Distinct from Gu's rational Lemma 3.2. Its algebraic and combinatorial pieces are proved unconditionally above; the full analytic homotopy construction producing `p` over `C(Σ, B)` for sufficiently large `n` with scalar restriction on `Y`, support condition (3), and integral identity (4) remains outside Lean. In `ClutchingFormData`, Proposition 3.1 consumes only the **localized image** of display (4) in `L_0(C(Σ, B))[1/2]`; taking that localized image as a premise does not verify Lemma 3.2.

## Distinction between outside citations and paper-internal unformalized inputs

Because Mathlib does not yet formalize Banach-algebraic/spectrum-level `L`-theory, equivariant `KK^G`, or topological surgery assembly, the hypothesis structures in `Defs/SpectraAndAssembly.lean` carry two distinct kinds of explicit inputs:

### Direct outside citations
- **Gu (v2, December 19, 2026 revision, `2612.04025v2`, Theorem 1.4):** Isolated per integral Hermitian form `q` in `GuFormTransferData` as the integral Witt-group transfer identity `[P(w_n), J] - [E_0, J] = 2[q]` in integral `L_0(B)` (display (2)), distinct from Gu's rational statement in Lemma 3.2.
- **Land–Nikolaus–Schlichting `[LNS23, Proposition 3.2]`:** Continuous-simplex realization giving homotopy invariance of `L` (`lns_homotopy_inv`).
- **Land–Nikolaus `[LN18]`:** Excision defect killed by `2` (`[LN18, Theorem 4.2]`, `excision_defect_two_killed`); scalar comparison on complex `C^*`-algebras identifying `β` with `±2b` (`[LN18, Theorem 2.8, Lemmas 4.8–4.9, Corollary 5.1]`); and the `2 × 2` realification matrix method (`[LN18, Proposition 5.3]`).
- **Meyer `[Mey00, Theorem 6.6]` & Meyer–Nest `[MN06]`:** Additive extension to `KK^G` (`meyer_thm_6_6_additive`), separated from mapping-cone exactness (`[MN06, §2]`), and the localization triangle `ΣN → P → A → N` (`[MN06, Proposition 4.6, Theorem 4.7]`).
- **Lück–Reich `[LR05]`, Lück `[Luc19]`, Ranicki `[Ran92, Ran07]`, Lück–Schick `[LS26]`, Hambleton–Pedersen `[HP04]`:** Relative assembly equivalence `u` away from `2` (`[LR05, Prop. 2.21; Luc19, Thm. 11.2(7)]`); finite-stabilizer comparison `v` away from `2` (`[LR05, Rem. 1.40; Ran92, Props. 22.33–22.34; LS26, §5]`); additive normal invariant and homotopy-decoration assembly vanishing (`[Ran07, Prop. 1.1; Ran92, Def. 18.1, Prop. 18.3; HP04, §10; Luc19, §7.3]`).

### Paper-internal analytic/topological inputs not formalized in Lean
- **Section 2:** Integral Witt-group dense-union continuity (`dense_union_colim`, `c0sum_as_dense_union`), compatible augmentation-amplification corner fiber comparison (`corner_fiber_isIso`), crossed-product preservation of exactness/homotopy/stability/countable sums, and cone comparison for `evalSuspMap`.
- **Section 3:** Injectivity of the Bott exterior product `β^{⊠ m} ⊠ -` for general complex Banach `*`-algebras `B` (display (1)), the analytic homotopy construction of Lemma 3.2 supplying the localized image of display (4) in `ClutchingFormData`, cellular finite-stabilizer vanishing `L(D_I) ≃ 0` (`finite_stab_vanishing`), `ℤ[1/2]`-spanning of `L_0(B)[1/2]` by integral forms, and iterated-suspension / `4`-periodicity equivalences.
- **Section 4:** Transport-category coset comparison equivalences (`comp_src_iso`, `comp_tgt_iso`), left Kan extension terminal-object equivalence (`asmb_H_iso`), and localizing-subcategory / finitely-generated dense-union reductions in `CountableAssemblyInput`.
- **Section 5:** Nonempty directed stage colimit identifications on sources and targets (`source_colim`, `target_colim`, `isIso_of_stage_isIso`), extension of `[LN18, Prop. 5.3]` realification from single algebras to the full transport diagram (`c_natural`, `r_natural`, `rc_src_double`, `rc_tgt_double`), diagram commutativity `u ≫ α_{G,R} ≫ j = v ≫ asmb_{G,F}`, torsion-free finite-family identification `tf_equiv`, and surgery bridges in `NormalInvariantInput` (injectivity of `conn_map`, asphericity `M ≃ Bπ`, torsion-freeness of `π`, and passage from spectrum split injectivity to injectivity of `locAway2Map per_asmb`).

## Restrictions preserved and consistency witnesses

- All main assembly equivalences and split injections hold after inverting `2` (`TwoInvertedCategory`).
- Theorem 1.1 keeps the algebraic target `L^{q,⟨-∞⟩}(RG)` (`L_alg G R`) strictly separate from the completed target `L(ℓ^1(G, F))` (`L_comp G R.completionField`), makes no claim of surjectivity onto the algebraic target, and makes no claim at the prime `2`.
- Corollary 1.3 proves `2`-primary order (`∃ k, 2^k • t(f) = 0`) and leaves the homeomorphism question open.
- `FarrellJonesAwayFrom2/Proofs/NonVacuity.lean` provides abstract consistency witnesses over a concrete `2`-inverted preadditive category `RatMatCat` (rational matrices) for the eight top-level input structures and their nested transfer/clutching structures, including `nonvac_fj_non_epi` (showing `FJAssemblySystem` does not force `alpha` to be epic) and `nonvac_normal_order_two` (showing `NormalInvariantInput` admits a nonzero `2`-torsion class `t_f = 1 ∈ ZMod 2`). These are abstract category-theoretic consistency models, not analytic realizations of `L`-theory.

## How this release was verified

All Lean sources and comparator inputs were checked on Lean `v4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) with pinned Mathlib `v4.35.0`:

- **Fresh clean build and axiom audit:** `./scripts/check.sh` passed from an empty build tree (`1527` Lake jobs, peak RSS `1.19 GiB` on `Defs/SpectraAndAssembly.lean`), verifying all `29` mapped declarations in `CLAIM_MAP.tsv` (with `1` unmapped row for `Lemma 3.2`) against `AUDIT.md` and `lake env lean PrintAxioms.lean` (`29/29` standard axioms only, zero custom axioms).
- **Native kernel replay (full library, all 13 modules including `Proofs.NonVacuity` built by `audit.py`):** Standard native replay with `leanchecker` passed on all `13` modules (`677` safe constants across `.olean`, `.olean.server`, and `.olean.private`; `0` skipped `unsafe`/`partial` helpers); `lake comparator --paranoid` checked exports of the `29` compared targets below.
- **Comparator checks (29 compared declarations in `comparator/comparator.json`; no separate whole-library export beyond comparator):**
  - `lake comparator` (standard: bundled `nanoda_bin` + Lean default kernel): `Your solution is okay!`
  - `lake comparator --paranoid` (bundled `nanoda_bin`, Lean paranoid kernel, `lean4lean` on `12,118` declarations, `con-leche` `--verified` on `12,121` declarations, `con-ron` `--verified` on `12,121` declarations, Lean default kernel): `Your solution is okay!`
  - Standalone `nanoda` `0.4.32` (two versions of one NanoDa implementation alongside bundled `nanoda_bin`): passed (`Your solution is okay!`) using a comparison run configuration with `"enable_nanoda"` omitted and `"external_kernels": {"nanoda": ["<path-to-nanoda-0.4.32-bin>"]}`, invoked via `lake comparator`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
