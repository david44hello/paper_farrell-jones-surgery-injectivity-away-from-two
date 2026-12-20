-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FarrellJonesAwayFrom2.Defs.AlgebraicCore
public import FarrellJonesAwayFrom2.Defs.SpectraAndAssembly
import FarrellJonesAwayFrom2.Proofs.BanachAndKK
import FarrellJonesAwayFrom2.Proofs.ClutchingAlgebra
import FarrellJonesAwayFrom2.Proofs.LocalizationAndTests
import FarrellJonesAwayFrom2.Proofs.MainTheorems
import FarrellJonesAwayFrom2.Proofs.MassGapStabilizer
import FarrellJonesAwayFrom2.Proofs.Realification
import FarrellJonesAwayFrom2.Proofs.TransportAndGroups
import FarrellJonesAwayFrom2.Proofs.VanishingAndAssembly

@[expose] public section

namespace FarrellJonesAwayFrom2

open CategoryTheory
open scoped BigOperators

/-! ### Main Theorems and Corollary (Section 1 & Section 5) -/

/-- Theorem 1.1(a): For every discrete group `G` and `R ∈ {ℤ, ℝ, ℂ}` (with `F = ℝ` for `ℤ, ℝ`
and `F = ℂ` for `ℂ`), the composite of Farrell–Jones assembly `α_{G, R}` from virtually cyclic
subgroups with completion `j : L^q(RG) → L(ℓ^1(G, F))` is an equivalence of spectra away from 2. -/
theorem fj_composite_equiv {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (S : FJAssemblySystem 𝒞)
    (G : Type) [Group G] (R : CoeffRing) :
    IsIso (S.alpha G R ≫ S.j G R) :=
  fj_composite_equiv_proof S G R

/-- Theorem 1.1(b): For every discrete group `G` and `R ∈ {ℤ, ℝ, ℂ}`, the Farrell–Jones
assembly map `α_{G, R} : H^G(E_{VCyc} G; L^{q,⟨-∞⟩}_R) → L^{q,⟨-∞⟩}(RG)` is split injective
as a map of spectra away from 2 (preserving the distinction between algebraic and completed
targets). -/
theorem fj_split_injective {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (S : FJAssemblySystem 𝒞)
    (G : Type) [Group G] (R : CoeffRing) :
    ∃ r : S.L_alg G R ⟶ S.D_VC G R, S.alpha G R ≫ r = 𝟙 (S.D_VC G R) :=
  fj_split_injective_proof S G R

/-- Theorem 1.1(c): For every torsion-free discrete group `G`, the integral Novikov assembly map
`BG_+ ∧ L^{q,⟨-∞⟩}(ℤ) → L^{q,⟨-∞⟩}(ℤG)` is split injective as a map of spectra away from 2. -/
theorem fj_torsion_free_novikov {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (S : FJAssemblySystem 𝒞)
    (G : Type) [Group G]
    (htf : ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) :
    ∃ r : S.L_alg G .int ⟶ S.BG_L_Z G,
      S.novikovMap G htf ≫ r = 𝟙 (S.BG_L_Z G) :=
  fj_torsion_free_novikov_proof S G htf

/-- Theorem 1.2(a): For every discrete group `G` and every complex `G`-`C^*`-algebra `A`
(without countability, separability, or unit assumptions), the completed assembly map
`asmb_{G, A} : H^G(E_{Fin} G; E_A^G) → L(ℓ^1(G, A))` is an equivalence away from 2. -/
theorem completed_assembly_complex {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (S : CompletedAssemblySystem 𝒞)
    (G : Type) [Group G] (A : S.ComplexGCStar G) :
    IsIso (S.asmComplex G A) :=
  completed_assembly_complex_proof S G A

/-- Theorem 1.2(b): For every discrete group `G` and every real `G`-`C^*`-algebra `A`
(without countability, separability, or unit assumptions), the completed assembly map
`asmb_{G, A} : H^G(E_{Fin} G; E_A^G) → L(ℓ^1(G, A))` is an equivalence away from 2,
with explicit realification inverse `(1/2) r_s asmb_{G, A_ℂ}^{-1} c_t`. -/
theorem completed_assembly_real {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (S : CompletedAssemblySystem 𝒞)
    (G : Type) [Group G] (A : S.RealGCStar G) :
    IsIso (S.asmReal G A) :=
  completed_assembly_real_proof S G A

/-- Corollary 1.3: Let `f : N → M` be an orientation-preserving homotopy equivalence of closed
connected oriented aspherical topological `n`-manifolds (`n ≥ 5`). Its additive surgery normal
invariant `t(f) ∈ H_n(M; P⟨1⟩)` has `2`-primary order (`∃ k, 2^k • t(f) = 0`). -/
theorem normal_invariant_two_primary {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (I : NormalInvariantInput 𝒞) :
    ∃ k : ℕ, (2 ^ k : ℤ) • I.t_f = 0 :=
  normal_invariant_two_primary_proof I (fun x => localized_away_two_kernel_iff_proof x)

/-! ### Supporting Lemmas and Propositions (Sections 2, 3, 4) -/

/-- Lemma 2.1: On real or complex Banach `*`-algebras, `L = L[1/2]` is homotopy invariant,
takes closed-ideal extensions to fiber sequences, inverts matrix corners, commutes with dense
directed unions, preserves `c_0`-sums, and satisfies `L(C_0(ℝ, B)) ≃ Ω L(B)`. -/
theorem banach_ltheory_properties {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (I : BanachLTheoryInput 𝒞) :
    (∀ {A B}, I.HomotopyEquiv A B → Nonempty (I.L A ≅ I.L B)) ∧
    (∀ {J B D}, I.ExactSeq J B D → I.FiberSeq (I.L J) (I.L B) (I.L D)) ∧
    (∀ {A B} (h : I.CornerIncl A B), IsIso (I.cornerMap h)) ∧
    (∀ {ι} {f : ι → I.BanachAlg} {B},
      I.DenseDirectedUnion ι f B → I.IsColim ι (fun i => I.L (f i)) (I.L B)) ∧
    (∀ {ι} {f : ι → I.BanachAlg} {B},
      I.C0Sum ι f B → I.IsCoprod ι (fun i => I.L (f i)) (I.L B)) ∧
    (∀ B, Nonempty (I.L (I.Susp B) ≅ I.Loop (I.L B))) :=
  banach_ltheory_properties_proof I

/-- Lemma 2.2: For countable discrete `G` and separable complex `G`-`C^*`-algebras `A`,
`A ↦ L_j(ℓ^1(G, A))` extends to homological functors on `KK^G` preserving countable sums
(via Meyer Theorem 6.6 additive extension plus mapping-cone exactness), and the pointwise
evaluation morphism `evalSuspMap A : L(ℓ^1(G, C_0(ℝ, A))) ⟶ L(C_0(ℝ, ℓ^1(G, A)))` is an
equivalence with `L(C_0(ℝ, ℓ^1(G, A))) ≃ Ω L(ℓ^1(G, A))`. -/
theorem kk_homological_extension {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (I : KKExtensionInput 𝒞) :
    I.ExtendsToHomologicalKKG I.crossed ∧
    ∀ A : I.SepGCStar,
      IsIso (I.evalSuspMap A) ∧
      Nonempty (I.banach.L (I.banach.Susp (I.crossed A)) ≅ I.banach.Loop (I.banach.L (I.crossed A))) :=
  kk_homological_extension_proof I

/-- Proposition 3.1: For finitely generated discrete `G` and separable complex `G`-`C^*`-algebra `A`,
if `L(ℓ^1(H, A)) ≃ 0` for every finite subgroup `H ≤ G`, then `L_r(ℓ^1(G, A)) = 0` in every degree
`r ∈ ℤ` (using per-form Gu v2 Theorem 1.4 integral transfer, per-form Bott multiplier `±2b` and
integral clutching on suspensions `C_0(ℝ^r, A)`, `ℤ[1/2]`-spanning, and `4`-periodicity). -/
theorem vanishing_finitely_generated (I : VanishingTransferInput) (A : I.SepAlg)
    (hfin : ∀ H : I.FinSubgroup, I.L_fin A H) :
    ∀ (r : ℤ) (x : I.L_deg A r), x = 0 :=
  vanishing_finitely_generated_proof I A hfin

/-- Lemma 4.1: For countable `G`, finite `H ≤ G`, and separable complex `H`-`C^*`-algebra `B`,
completed assembly `asmb_{G, Ind_H^G B}` is an equivalence away from 2 (no division by `|H|`). -/
theorem induction_assembly_equiv {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (I : InductionInput 𝒞) :
    IsIso I.asmb_G :=
  induction_assembly_equiv_proof I

/-- Proposition 4.2: Theorem 1.2 holds for countable discrete `G` and separable complex
`G`-`C^*`-algebra `A` (via Meyer–Nest localization, Lemma 4.1, and Proposition 3.1). -/
theorem countable_separable_assembly_equiv {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (I : CountableAssemblyInput 𝒞) (A : I.SepGCStar) :
    IsIso (I.asmb A) :=
  countable_separable_assembly_equiv_proof I A

/-! ### Section 6: Two tests of the hypotheses -/

/-- Section 6.1 (Why finite isotropy matters): For an odd prime `p`, if `L_1(ℂ C_p) = 0`
and `H_1(BC_p; L(ℂ))` contains a copy of `ℤ/pℤ`, then no homomorphism
`H_1(BC_p; L(ℂ)) → L_1(ℂ C_p)` is injective. -/
theorem finite_isotropy_counterexample (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {H1 L1 : Type*} [AddCommGroup H1] [AddCommGroup L1]
    (hL1 : ∀ y : L1, y = 0)
    (emb : ZMod p →+ H1) (hemb : Function.Injective emb)
    (f : H1 →+ L1) :
    ¬ Function.Injective f :=
  finite_isotropy_counterexample_proof p hp hp2 hL1 emb hemb f

/-- Section 6.2 (Why completion uses `1/2`): An additive `ℤ/2ℤ`-invariant descending to `L_0`
(vanishing on hyperbolic forms `x + x̄` since `2 c_1 ≡ 0 (mod 2)`) that vanishes on the image of
`L_0(ℂ[ℤ^2])` and is nonzero on the Hopf pullback class shows `L_0(ℂ[ℤ^2]) → L_0(ℓ^1(ℤ^2, ℂ))`
is not surjective. -/
theorem integral_completion_not_surjective
    {L0_alg L0_comp : Type*} [AddCommGroup L0_alg] [AddCommGroup L0_comp]
    (comp : L0_alg →+ L0_comp)
    (c1_mod2 : L0_comp →+ ZMod 2)
    (h_alg_zero : ∀ x : L0_alg, c1_mod2 (comp x) = 0)
    (hopf : L0_comp) (h_hopf : c1_mod2 hopf = 1) :
    ¬ Function.Surjective comp ∧
    ∀ n : ℤ, ((n + n : ℤ) : ZMod 2) = 0 :=
  integral_completion_not_surjective_proof comp c1_mod2 h_alg_zero hopf h_hopf

/-! ### Unconditional Concrete Algebraic, Combinatorial, and Localization Core -/

/-- Section 2 (Projection intertwiner): For idempotents `p, q` in any ring,
`w = q p + (1 - q)(1 - p)` intertwines `p` and `q`: `w p = q w = q p`. -/
theorem projection_intertwiner_eq {R : Type*} [Ring R] (p q : R)
    (hp : p * p = p) (hq : q * q = q) :
    intertwiner p q * p = q * intertwiner p q ∧ intertwiner p q * p = q * p :=
  projection_intertwiner_eq_proof p q hp hq

/-- Section 3.2 (Gu's column inner product): Over any `*`-ring with `2` invertible,
`W^♯ W = 1` for `W = (r, a r / 2, a(1 + r / 2))^T` with `r = 1 - a^* a` and pairing `diag(1, -1, 1)`. -/
theorem gu_column_inner_product {R : Type*} [Ring R] [StarRing R] [Invertible (2 : R)]
    (a : R) :
    guColumnAdjoint a * guColumn a = 1 :=
  gu_column_inner_product_proof a

/-- Section 3.2 (Gu's projection): `F = W W^♯` is an idempotent self-adjoint matrix for the
signature pairing `J = diag(1, -1, 1)`, and its `(2, 2)` entry equals `(1 - s)(1 + s/2)^2`
where `s = 1 - a a^*`. -/
theorem gu_proj_idempotent_and_selfadjoint {R : Type*} [Ring R] [StarRing R] [Invertible (2 : R)]
    (a : R) :
    guProj a * guProj a = guProj a ∧
    guSharp (guProj a) = guProj a ∧
    guProj a 2 2 = (1 - guLeftDefect a) * (1 + guLeftDefect a * ⅟(2 : R)) *
      (1 + guLeftDefect a * ⅟(2 : R)) :=
  gu_proj_idempotent_and_selfadjoint_proof a

/-- Section 3.2 (Unitary clutching defect): For `a = 1 + v(u - 1)` with `v^* = v`,
`u^* u = u u^* = 1`, and `u, u^*` commuting with `v`, both defects satisfy
`1 - a^* a = 1 - a a^* = -(u^* - 1)(u - 1)(v^2 - v)`. -/
theorem gu_unitary_defect_identity {R : Type*} [Ring R] [StarRing R] (v u : R)
    (hv : star v = v) (hu1 : star u * u = 1) (hu2 : u * star u = 1)
    (hcomm1 : u * v = v * u) (hcomm2 : star u * v = v * star u) :
    guDefect (1 + v * (u - 1)) = -((star u - 1) * (u - 1)) * (v * v - v) ∧
    guLeftDefect (1 + v * (u - 1)) = -((star u - 1) * (u - 1)) * (v * v - v) :=
  gu_unitary_defect_identity_proof v u hv hu1 hu2 hcomm1 hcomm2

/-- Section 3.2 (Mass-gap telescoping): For `z : ℕ → ℝ` padded with `z m = 0`,
the mass gaps `Δ_{j+1}(z) = (j + 1)(z(j) - z(j + 1))` sum to `∑_{j < m} z(j)`. -/
theorem mass_gap_sum_eq_total (z : ℕ → ℝ) (m : ℕ) (hpad : z m = 0) :
    ∑ j ∈ Finset.range m, massGap z j = ∑ j ∈ Finset.range m, z j :=
  mass_gap_sum_eq_total_proof z m hpad

/-- Section 3.2 (Mass-gap pigeonhole): If `m > 0`, `z m = 0`, and `∑_{j < m} z(j) = 1`,
then some rank `j < m` has gap `Δ_{j+1}(z) ≥ 1 / m = 20 δ` (where `δ = 1 / (20 m)`). -/
theorem mass_gap_pigeonhole (z : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (hpad : z m = 0)
    (hsum : ∑ j ∈ Finset.range m, z j = 1) :
    ∃ j < m, (1 : ℝ) / (m : ℝ) ≤ massGap z j :=
  mass_gap_pigeonhole_proof z m hm hpad hsum

/-- Section 3.2 (Strict-gap atom matching): If `S, S' : Finset G` have the same size, `S` has
strict gap `> d` in `z`, `S'` is a top-mass set in `z'`, and `∀ x ≠ y`,
`|z x - z'(g⁻¹ x)| + |z y - z'(g⁻¹ y)| ≤ d`, then `S = g • S'`. -/
theorem strict_gap_atom_matching {G : Type*} [Group G] [DecidableEq G]
    (z z' : G → ℝ) (g : G) (S S' : Finset G) (d : ℝ)
    (hcard : S.card = S'.card)
    (hgap : ∀ x ∈ S, ∀ y, y ∉ S → d < z x - z y)
    (htop : ∀ x ∈ S', ∀ y, y ∉ S' → z' y ≤ z' x)
    (hdist : ∀ x y : G, x ≠ y →
      |z x - z' (g⁻¹ * x)| + |z y - z' (g⁻¹ * y)| ≤ d) :
    S = S'.image (g * ·) :=
  strict_gap_atom_matching_proof z z' g S S' d hcard hgap htop hdist

/-- Section 3.3 (Finite stabilizers): For every discrete group `G` and every nonempty finite
subset `S ⊆ G`, the left-translation stabilizer `leftStab S` is finite of cardinality `≤ |S|`. -/
theorem finite_subset_stabilizer_finite {G : Type*} [Group G] (S : Finset G) (hS : S.Nonempty) :
    Finite (leftStab S) ∧ Nat.card (leftStab S) ≤ S.card :=
  finite_subset_stabilizer_finite_proof S hS

/-- Section 3.3 (Finite tuple stabilizers): For every discrete group `G` and every indexed tuple
`T : ι → Finset G` containing at least one nonempty finite subset `T i₀`, the joint stabilizer
`tupleStab T` is finite with `Nat.card (tupleStab T) ≤ (T i₀).card`. -/
theorem finite_tuple_stabilizer_finite {G : Type*} [Group G] {ι : Type*}
    (T : ι → Finset G) (i₀ : ι) (hT : (T i₀).Nonempty) :
    Finite (tupleStab T) ∧ Nat.card (tupleStab T) ≤ (T i₀).card :=
  finite_tuple_stabilizer_finite_proof T i₀ hT

/-- Section 4.2 (Corner-inclusion unitization): For a multiplicative `*`-preserving map `f : R → S`
whose image of `1` is a self-adjoint idempotent `e = f 1` acting as a two-sided unit on `im f`,
`(x, t) ↦ (f x + t(1 - e), t)` preserves `1`, `+`, `*`, `*`-involution, and augmentation. -/
theorem corner_unitization_hom {F R S : Type*} [CommRing F] [StarRing F]
    [Ring R] [StarRing R] [Ring S] [StarRing S]
    [Algebra F R] [Algebra F S]
    (f : R → S)
    (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_mul : ∀ x y, f (x * y) = f x * f y)
    (hf_star : ∀ x, f (star x) = star (f x))
    (h_alg_star : ∀ t : F, star (algebraMap F S t) = algebraMap F S (star t))
    (hf_left : ∀ x, f 1 * f x = f x)
    (hf_right : ∀ x, f x * f 1 = f x) :
    cornerUnitMap f (1, (1 : F)) = (1, (1 : F)) ∧
    (∀ p q : R × F, cornerUnitMap f (p + q) = cornerUnitMap f p + cornerUnitMap f q) ∧
    (∀ p q : R × F, cornerUnitMap f (p * q) = cornerUnitMap f p * cornerUnitMap f q) ∧
    (∀ p : R × F, cornerUnitMap f (star p) = star (cornerUnitMap f p)) ∧
    (∀ p : R × F, (cornerUnitMap f p).2 = p.2) :=
  corner_unitization_hom_proof f hf_add hf_mul hf_star h_alg_star hf_left hf_right

/-- Section 4.2 (Coset cofinal enlargement and stabilizer identification): Any finite subset
`P ⊆ S × (G ⧸ H)` embeds in a finite `P' ⊇ P` meeting every `G`-orbit component at a base
index `(s₀, H)`, and `g ∈ cosetBaseStab H s₀ ↔ g ∈ H ∧ g • s₀ = s₀`. -/
theorem coset_cofinal_enlargement_and_stab {G S : Type*} [Group G] [MulAction G S]
    (H : Subgroup G) [DecidableEq S] [DecidableEq (G ⧸ H)]
    (P : Finset (S × (G ⧸ H))) :
    (∃ P' : Finset (S × (G ⧸ H)), P ⊆ P' ∧
      ∀ p ∈ P', ∃ (g : G) (s₀ : S),
        (s₀, (QuotientGroup.mk 1 : G ⧸ H)) ∈ P' ∧
        diagCosetAct H g (s₀, (QuotientGroup.mk 1 : G ⧸ H)) = p) ∧
    (∀ (s₀ : S) (g : G), g ∈ cosetBaseStab H s₀ ↔ g ∈ H ∧ g • s₀ = s₀) :=
  coset_cofinal_enlargement_and_stab_proof H P

/-- Section 5.1 (Directedness of countable subgroups): Every countable subset of a group `G`
generates a countable subgroup, and any two countable subgroups lie in a common countable
subgroup. -/
theorem countable_subgroups_directed {G : Type*} [Group G] :
    (∀ S : Set G, S.Countable → (Subgroup.closure S : Set G).Countable) ∧
    (∀ K₁ K₂ : Subgroup G, (K₁ : Set G).Countable → (K₂ : Set G).Countable →
      ∃ K : Subgroup G, K₁ ≤ K ∧ K₂ ≤ K ∧ (K : Set G).Countable) :=
  countable_subgroups_directed_proof

/-- Section 5.2 (Realification 2×2 matrix algebra): Over any `*`-ring `A`, the realification map
`r(a + ib) = [[a, -b], [b, a]]` is injective, preserves `1`, `+`, `*`, and conjugate-transpose,
and sends `c(a) = (a, 0)` to the orthogonal double `diag(a, a)`. -/
theorem realify_star_ring_hom_and_double {A : Type*} [Ring A] [StarRing A] :
    Function.Injective (realifyMatrix (A := A)) ∧
    realifyMatrix (1 : Complexify A) = 1 ∧
    (∀ z w : Complexify A, realifyMatrix (z + w) = realifyMatrix z + realifyMatrix w) ∧
    (∀ z w : Complexify A, realifyMatrix (z * w) = realifyMatrix z * realifyMatrix w) ∧
    (∀ z : Complexify A, realifyMatrix (star z) = (realifyMatrix z).conjTranspose) ∧
    (∀ a : A, realifyMatrix (complexifyIncl a) = Matrix.diagonal ![a, a]) :=
  realify_star_ring_hom_and_double_proof

/-- Section 5.2 (Abstract realification two-sided inverse): In any `2`-inverted preadditive
category, natural complexification/realification maps with `c ≫ r = 2 • 𝟙` and invertible
complex assembly give an explicit two-sided inverse `(1/2) (c_t ≫ asmb_ℂ^{-1} ≫ r_s)` to
real assembly. -/
theorem realification_two_sided_inverse {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞]
    {SR TR SC TC : 𝒞}
    (asmR : SR ⟶ TR) (asmC : SC ⟶ TC) [IsIso asmC]
    (cS : SR ⟶ SC) (cT : TR ⟶ TC) (rS : SC ⟶ SR) (rT : TC ⟶ TR)
    (hc : asmR ≫ cT = cS ≫ asmC)
    (hr : asmC ≫ rT = rS ≫ asmR)
    (hrcS : cS ≫ rS = 𝟙 SR + 𝟙 SR)
    (hrcT : cT ≫ rT = 𝟙 TR + 𝟙 TR) :
    let invR : TR ⟶ SR := TwoInvertedCategory.half (cT ≫ inv asmC ≫ rS)
    asmR ≫ invR = 𝟙 SR ∧ invR ≫ asmR = 𝟙 TR :=
  realification_two_sided_inverse_proof asmR asmC cS cT rS rT hc hr hrcS hrcT

/-- Section 5.4 (Kernel of localization away from 2): In any abelian group `A`, an element `x`
maps to `0` in `A[1/2] = LocalizedModule (Submonoid.powers 2) A` if and only if some power of `2`
annihilates `x`. -/
theorem localized_away_two_kernel_iff {A : Type*} [AddCommGroup A] (x : A) :
    LocalizedModule.mk x (1 : Submonoid.powers (2 : ℤ)) = 0 ↔
      ∃ k : ℕ, (2 ^ k : ℤ) • x = 0 :=
  localized_away_two_kernel_iff_proof x

/-- Section 6.1 (Odd-prime torsion survives inverting 2): For any odd prime `p`, `2` is a unit
in `ℤ/pℤ` and `ℤ/pℤ` is nontrivial. -/
theorem odd_prime_two_is_unit_zmod (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    IsUnit (2 : ZMod p) ∧ ∃ x : ZMod p, x ≠ 0 :=
  odd_prime_two_is_unit_zmod_proof p hp hp2

end FarrellJonesAwayFrom2
