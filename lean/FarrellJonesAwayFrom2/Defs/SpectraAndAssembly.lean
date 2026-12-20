-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

namespace FarrellJonesAwayFrom2

open CategoryTheory

/-! ### Localized homotopy category of spectra away from 2 -/

/-- A preadditive category in which multiplication by `2` is invertible on morphism sets,
modeling the homotopy category of spectra with `2` inverted (`L[1/2]`). -/
class TwoInvertedCategory (𝒞 : Type*) [Category 𝒞] [Preadditive 𝒞] where
  half : ∀ {X Y : 𝒞}, (X ⟶ Y) → (X ⟶ Y)
  two_mul_half : ∀ {X Y : 𝒞} (f : X ⟶ Y), half f + half f = f
  half_two_mul : ∀ {X Y : 𝒞} (f : X ⟶ Y), half (f + f) = f
  half_comp : ∀ {X Y Z : 𝒞} (f : X ⟶ Y) (g : Y ⟶ Z), half f ≫ g = half (f ≫ g)
  comp_half : ∀ {X Y Z : 𝒞} (f : X ⟶ Y) (g : Y ⟶ Z), f ≫ half g = half (f ≫ g)

/-- Zero object predicate in a preadditive category: `𝟙 X = 0`. -/
def IsZeroSpectrum {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] (X : 𝒞) : Prop :=
  𝟙 X = 0

/-- Ground rings `R ∈ {ℤ, ℝ, ℂ}` for Theorem 1.1. -/
inductive CoeffRing where
  | int
  | real
  | complex
  deriving DecidableEq

/-- Scalar fields `F ∈ {ℝ, ℂ}` for Banach `*`-algebras and `C^*`-algebras. -/
inductive ScalarField where
  | real
  | complex
  deriving DecidableEq

/-- Completed coefficient field `F` attached to `R`: `ℝ` for `ℤ, ℝ` and `ℂ` for `ℂ` (Theorem 1.1). -/
def CoeffRing.completionField : CoeffRing → ScalarField
  | .int => .real
  | .real => .real
  | .complex => .complex

/-! ### Section 2: Localized projective L-theory of Banach *-algebras (Lemma 2.1) -/

/-- Explicit external inputs for Lemma 2.1 on Banach `*`-algebras over `ℝ` or `ℂ`:
homotopy invariance via continuous simplices (Land–Nikolaus–Schlichting Prop. 3.2),
excision defect killed by `2` (Land–Nikolaus Thm. 4.2), corner invariance via the compatible
augmentation-amplification square (`0 → A → A^+ → F → 0` to `0 → M_n(A) → M_n(A^+) → M_n(F) → 0`)
and unital Morita invariance on the middle and quotient terms, continuity on dense directed
unions (from integral Witt-group approximation), and contractible cones `C_0([0, 1), B)`. -/
structure BanachLTheoryInput (𝒞 : Type*) [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] where
  BanachAlg : Type
  L : BanachAlg → 𝒞
  Loop : 𝒞 → 𝒞
  Scalar : BanachAlg
  Unitize : BanachAlg → BanachAlg
  HomotopyEquiv : BanachAlg → BanachAlg → Prop
  ExactSeq : BanachAlg → BanachAlg → BanachAlg → Prop
  CornerIncl : BanachAlg → BanachAlg → Prop
  DenseDirectedUnion : (ι : Type) → (ι → BanachAlg) → BanachAlg → Prop
  C0Sum : (ι : Type) → (ι → BanachAlg) → BanachAlg → Prop
  Cone : BanachAlg → BanachAlg
  Susp : BanachAlg → BanachAlg
  FiberSeq : 𝒞 → 𝒞 → 𝒞 → Prop
  IsColim : (ι : Type) → (ι → 𝒞) → 𝒞 → Prop
  IsCoprod : (ι : Type) → (ι → 𝒞) → 𝒞 → Prop
  /-- External input [LNS23, Proposition 3.2]: realization on continuous simplices makes `L`
  homotopy invariant on Banach `*`-algebras. -/
  lns_homotopy_inv : ∀ {A B}, HomotopyEquiv A B → Nonempty (L A ≅ L B)
  /-- External input [LN18, Theorem 4.2]: for a closed-ideal extension `0 → I → B → D → 0`,
  the excision defect is a `C_2`-Tate spectrum whose homotopy groups are `2`-torsion. -/
  excisionDefect : ∀ {I B D}, ExactSeq I B D → 𝒞
  excision_defect_two_killed : ∀ {I B D} (h : ExactSeq I B D),
    (𝟙 (excisionDefect h)) + (𝟙 (excisionDefect h)) = 0
  excision_of_zero_defect : ∀ {I B D} (h : ExactSeq I B D),
    IsZeroSpectrum (excisionDefect h) → FiberSeq (L I) (L B) (L D)
  /-- Augmentation exact sequence `0 → A → A^+ → F → 0` for each Banach `*`-algebra `A`. -/
  aug_exact : ∀ A, ExactSeq A (Unitize A) Scalar
  /-- Matrix amplification of the augmentation sequence for a corner `A ↪ B = M_n(A)`:
  `0 → B → M_n(A^+) → M_n(F) → 0` (Section 2). -/
  ampUnit : ∀ {A B}, CornerIncl A B → BanachAlg
  ampScalar : ∀ {A B}, CornerIncl A B → BanachAlg
  amp_aug_exact : ∀ {A B} (h : CornerIncl A B), ExactSeq B (ampUnit h) (ampScalar h)
  /-- Actual vertical morphisms in the compatible augmentation square for a matrix corner `h`. -/
  cornerMap : ∀ {A B}, CornerIncl A B → (L A ⟶ L B)
  cornerUnitMap : ∀ {A B} (h : CornerIncl A B), (L (Unitize A) ⟶ L (ampUnit h))
  cornerScalarMap : ∀ {A B} (h : CornerIncl A B), (L Scalar ⟶ L (ampScalar h))
  /-- Unital Morita invariance on the middle (`A^+ ↪ M_n(A^+)`) and quotient (`F ↪ M_n(F)`). -/
  unital_morita_middle : ∀ {A B} (h : CornerIncl A B), IsIso (cornerUnitMap h)
  unital_morita_scalar : ∀ {A B} (h : CornerIncl A B), IsIso (cornerScalarMap h)
  /-- Restricted fiber-comparison step on the compatible augmentation square of the corner `h`:
  when both horizontal rows are fiber sequences and the unital middle and quotient vertical maps
  are equivalences, the induced corner map `cornerMap h : L A ⟶ L B` is an equivalence. -/
  corner_fiber_isIso : ∀ {A B} (h : CornerIncl A B),
    FiberSeq (L A) (L (Unitize A)) (L Scalar) →
    FiberSeq (L B) (L (ampUnit h)) (L (ampScalar h)) →
    IsIso (cornerUnitMap h) →
    IsIso (cornerScalarMap h) →
    IsIso (cornerMap h)
  /-- Integral Witt-group continuity on dense directed unions (Section 2 proof) passed to `L[1/2]`. -/
  dense_union_colim : ∀ {ι} {f : ι → BanachAlg} {B},
    DenseDirectedUnion ι f B → IsColim ι (fun i => L (f i)) (L B)
  /-- Finite partial sums of a `c_0`-sum form a dense directed union whose colimit is the coproduct. -/
  c0sum_as_dense_union : ∀ {ι} {f : ι → BanachAlg} {B},
    C0Sum ι f B →
    ∃ (κ : Type) (g : κ → BanachAlg),
      DenseDirectedUnion κ g B ∧
      (IsColim κ (fun k => L (g k)) (L B) → IsCoprod ι (fun i => L (f i)) (L B))
  /-- Evaluation of the contractible cone `C_0([0, 1), B)` at `0` has kernel `C_0(ℝ, B)`. -/
  cone_exact : ∀ B, ExactSeq (Susp B) (Cone B) B
  cone_contractible : ∀ B, IsZeroSpectrum (L (Cone B))
  fiber_of_zero_middle : ∀ {X Y Z : 𝒞}, FiberSeq X Y Z → IsZeroSpectrum Y → Nonempty (X ≅ Loop Z)

/-! ### Section 2: Extension to equivariant KK-theory (Lemma 2.2) -/

/-- Explicit external inputs for Lemma 2.2 on countable discrete `G` and separable complex
`G`-`C^*`-algebras: Meyer Theorem 6.6 additive extension on `KK^G` from split exactness,
homotopy invariance, stability (unitary untwisting `a[g] ↦ a(λ_g ⊗ 1)[g]`), and countable sums;
separate mapping-cone exactness step (Meyer–Nest §2); and explicit pointwise-evaluation map
`evalMap : L(ℓ^1(G, C_0(ℝ, A))) ⟶ L(C_0(ℝ, ℓ^1(G, A)))`. -/
structure KKExtensionInput (𝒞 : Type*) [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] where
  banach : BanachLTheoryInput 𝒞
  SepGCStar : Type
  crossed : SepGCStar → banach.BanachAlg
  suspCoeff : SepGCStar → SepGCStar
  coneCoeff : SepGCStar → SepGCStar
  ExtendsToAdditiveKKG : (SepGCStar → banach.BanachAlg) → Prop
  ExactOnMappingCones : (SepGCStar → banach.BanachAlg) → Prop
  ExtendsToHomologicalKKG : (SepGCStar → banach.BanachAlg) → Prop
  PreservesSplitExact : (SepGCStar → banach.BanachAlg) → Prop
  PreservesHomotopy : (SepGCStar → banach.BanachAlg) → Prop
  PreservesStability : (SepGCStar → banach.BanachAlg) → Prop
  PreservesCountableSums : (SepGCStar → banach.BanachAlg) → Prop
  /-- External input [Mey00, Theorem 6.6]: additivity, split exactness, homotopy invariance,
  and stability yield an additive extension to `KK^G` preserving countable sums. -/
  meyer_thm_6_6_additive : ∀ F : SepGCStar → banach.BanachAlg,
    PreservesSplitExact F → PreservesHomotopy F → PreservesStability F →
    PreservesCountableSums F → ExtendsToAdditiveKKG F
  /-- Mapping-cone exactness from crossed-product pullback + excision (Section 2, [MN06, §2]). -/
  crossed_mapping_cone_exact :
    (∀ {I B D}, banach.ExactSeq I B D → banach.FiberSeq (banach.L I) (banach.L B) (banach.L D)) →
    ExactOnMappingCones crossed
  /-- Additive extension to `KK^G` together with mapping-cone exactness gives a homological
  functor on `KK^G` preserving countable sums [MN06, §2]. -/
  homological_of_additive_and_cones : ∀ F : SepGCStar → banach.BanachAlg,
    ExtendsToAdditiveKKG F → ExactOnMappingCones F → ExtendsToHomologicalKKG F
  crossed_split_exact :
    (∀ {I B D}, banach.ExactSeq I B D → banach.FiberSeq (banach.L I) (banach.L B) (banach.L D)) →
    PreservesSplitExact crossed
  crossed_homotopy :
    (∀ {A B}, banach.HomotopyEquiv A B → Nonempty (banach.L A ≅ banach.L B)) →
    PreservesHomotopy crossed
  crossed_stability :
    (∀ {A B} (h : banach.CornerIncl A B), IsIso (banach.cornerMap h)) →
    (∀ {ι} {f : ι → banach.BanachAlg} {B},
      banach.DenseDirectedUnion ι f B → banach.IsColim ι (fun i => banach.L (f i)) (banach.L B)) →
    PreservesStability crossed
  crossed_countable_sums :
    (∀ {ι} {f : ι → banach.BanachAlg} {B},
      banach.C0Sum ι f B → banach.IsCoprod ι (fun i => banach.L (f i)) (banach.L B)) →
    PreservesCountableSums crossed
  /-- The actual pointwise-evaluation morphism `L(ℓ^1(G, C_0(ℝ, A))) ⟶ L(C_0(ℝ, ℓ^1(G, A)))`. -/
  evalSuspMap : ∀ A,
    banach.L (crossed (suspCoeff A)) ⟶ banach.L (banach.Susp (crossed A))
  /-- Coefficient cone exact sequence `0 → ℓ^1(G, C_0(ℝ, A)) → ℓ^1(G, C_0([0, 1), A)) → ℓ^1(G, A) → 0`. -/
  coeff_cone_exact : ∀ A, banach.ExactSeq (crossed (suspCoeff A)) (crossed (coneCoeff A)) (crossed A)
  coeff_cone_zero : ∀ A, IsZeroSpectrum (banach.L (crossed (coneCoeff A)))
  /-- Excision on the cone comparison square (identity on evaluation quotients `ℓ^1(G, A)` and
  both cones contractible) implies the actual pointwise-evaluation map `evalSuspMap A` is an iso. -/
  eval_susp_isIso_of_cones : ∀ A,
    banach.FiberSeq (banach.L (crossed (suspCoeff A)))
      (banach.L (crossed (coneCoeff A))) (banach.L (crossed A)) →
    banach.FiberSeq (banach.L (banach.Susp (crossed A)))
      (banach.L (banach.Cone (crossed A))) (banach.L (crossed A)) →
    IsZeroSpectrum (banach.L (crossed (coneCoeff A))) →
    IsZeroSpectrum (banach.L (banach.Cone (crossed A))) →
    IsIso (evalSuspMap A)

/-! ### Section 3: Hermitian transfer with odd torsion (Proposition 3.1) -/

/-- Isolated analytic input from Gu (v2, Dec 19, 2026, `2612.04025v2`, Theorem 1.4) for a single
integral Hermitian form `q`: produces an integral transfer projection class `Pw` and a scalar
projection class `E_0` in integral `L_0(B)` satisfying `[P(w_n), J] - [E_0, J] = 2[q]` (display (2)),
distinct from Gu's rational Lemma 3.2. -/
structure GuFormTransferData (L0_B_int : Type*) [AddCommGroup L0_B_int]
    (iotaEps_int : L0_B_int →+ L0_B_int) (qClass : L0_B_int) where
  Pw : L0_B_int
  E0 : L0_B_int
  gu_v2_thm_1_4_identity : Pw - E0 = (2 : ℤ) • qClass
  E0_scalar : iotaEps_int E0 = E0

/-- Per-form clutching and finite-stabilizer data for Proposition 3.1 (Section 3.1–3.3):
dimension `m`, parameter space `Σ = (S^2)^m`, cell algebra `D`, and Bott exterior product
`β^{⊠ m} ⊠ -` are allowed to depend on the individual integral form `q`. -/
structure ClutchingFormData {FinSubgroup : Type} (L_fin : FinSubgroup → Prop)
    (L0_B_loc : Type*) [AddCommGroup L0_B_loc]
    (iotaEps_loc : L0_B_loc →+ L0_B_loc) (Pw_loc : L0_B_loc) where
  L0_SigmaB : Type
  [instAddGroupSigmaB : AddCommGroup L0_SigmaB]
  L0_D : Type
  [instAddGroupD : AddCommGroup L0_D]
  iotaEps_SigmaB : L0_SigmaB →+ L0_SigmaB
  iotaEps_D : L0_D →+ L0_D
  /-- Bott exterior multiplication `β^{⊠ m} ⊠ -` (display (1)), injective after inverting `2`
  via Land–Nikolaus Thm. 2.8, Lemmas 4.8–4.9, and Cor. 5.1 (`β = ±2b`). -/
  bottMul : L0_B_loc →+ L0_SigmaB
  bottMul_injective : Function.Injective bottMul
  bottMul_comm_iotaEps : ∀ x, iotaEps_SigmaB (bottMul x) = bottMul (iotaEps_loc x)
  /-- Integral clutching class `[p, J'] ∈ L_0(D)` and ambient extension + reduction `ρ`
  satisfying `ρ[p, J'] = β^{⊠ m} ⊠ [P(w_n), J]` (display (4); analytic construction external). -/
  clutchClass : L0_D
  rhoExtend : L0_D →+ L0_SigmaB
  rhoExtend_comm_iotaEps : ∀ y, iotaEps_SigmaB (rhoExtend y) = rhoExtend (iotaEps_D y)
  integral_clutching_identity : rhoExtend clutchClass = bottMul Pw_loc
  /-- Finite-stabilizer cell algebra vanishing (Section 3.3): if `L(ℓ^1(H, A)) ≃ 0` for every
  finite subgroup `H ≤ G`, then `L(D_I) ≃ 0`, so `(ι ε)_* = id` on `L_0(D)`. -/
  finite_stab_vanishing : (∀ H : FinSubgroup, L_fin H) → ∀ y : L0_D, iotaEps_D y = y

attribute [instance] ClutchingFormData.instAddGroupSigmaB
attribute [instance] ClutchingFormData.instAddGroupD

/-- Degree-zero transfer data for a single separable complex `G`-`C^*`-algebra `A` (with
per-form Gu v2 Theorem 1.4 transfer and per-form clutching, plus `ℤ[1/2]`-spanning of `L_0(B)[1/2]`
by integral Hermitian forms). -/
structure VanishingDegZeroData {FinSubgroup : Type} (L_fin : FinSubgroup → Prop)
    (L0_I : Type*) [AddCommGroup L0_I] where
  IntegralForm : Type
  L0_B_int : Type
  [instAddGroupBInt : AddCommGroup L0_B_int]
  L0_B_loc : Type
  [instAddGroupBLoc : AddCommGroup L0_B_loc]
  formClass : IntegralForm → L0_B_int
  iotaEps_int : L0_B_int →+ L0_B_int
  iotaEps_loc : L0_B_loc →+ L0_B_loc
  toLoc : L0_B_int →+ L0_B_loc
  toLoc_comm_iotaEps : ∀ x, iotaEps_loc (toLoc x) = toLoc (iotaEps_int x)
  /-- Localization away from 2: `L0_B_loc = L_0(B)[1/2]` has no `2`-torsion. -/
  no_two_torsion_loc : ∀ x : L0_B_loc, (2 : ℤ) • x = 0 → x = 0
  /-- Per-form Gu v2 Theorem 1.4 integral Witt transfer identity. -/
  gu_transfer : ∀ q : IntegralForm, GuFormTransferData L0_B_int iotaEps_int (formClass q)
  /-- Per-form clutching and finite-stabilizer vanishing data (allowing `m, D, β^{⊠ m}` to depend on `q`). -/
  clutchData : ∀ q : IntegralForm,
    ClutchingFormData L_fin L0_B_loc iotaEps_loc (toLoc (gu_transfer q).Pw)
  /-- Integral form classes span `L_0(B)[1/2]` over `ℤ[1/2]`: any subgroup containing all
  `toLoc (formClass q)` and closed under dividing by `2` is all of `L_0(B)[1/2]`. -/
  forms_span_over_Z_half : ∀ P : AddSubgroup L0_B_loc,
    (∀ q : IntegralForm, toLoc (formClass q) ∈ P) →
    (∀ y : L0_B_loc, (2 : ℤ) • y ∈ P → y ∈ P) →
    ∀ x : L0_B_loc, x ∈ P
  /-- Augmentation kernel embedding: `L_0(I)[1/2] = ker(ι ε)_*` in `L_0(B)[1/2]`. -/
  L0_I_embeds : L0_I →+ L0_B_loc
  L0_I_embeds_inj : Function.Injective L0_I_embeds
  L0_I_in_ker : ∀ x : L0_I, iotaEps_loc (L0_I_embeds x) = 0

attribute [instance] VanishingDegZeroData.instAddGroupBInt
attribute [instance] VanishingDegZeroData.instAddGroupBLoc

/-- Full inputs for Proposition 3.1 on a finitely generated discrete group `G`, applying the
degree-zero transfer deduction separately to each iterated suspension `C_0(ℝ^r, A)` (with
inherited finite-subgroup vanishing from Lemma 2.2) and extending to all `r ∈ ℤ` by `4`-periodicity. -/
structure VanishingTransferInput where
  G : Type
  [instGroupG : Group G]
  FinSubgroup : Type
  SepAlg : Type
  L_fin : SepAlg → FinSubgroup → Prop
  L_deg : SepAlg → ℤ → Type
  [instAddGroupDeg : ∀ A r, AddCommGroup (L_deg A r)]
  /-- Degree-zero transfer data for every separable complex `G`-`C^*`-algebra `A`. -/
  degZero : ∀ A : SepAlg, VanishingDegZeroData (L_fin A) (L_deg A 0)
  /-- Iterated suspension `A ↦ C_0(ℝ^r, A)` preserving finite-subgroup vanishing (Lemma 2.2). -/
  suspPow : ℕ → SepAlg → SepAlg
  susp_preserves_fin_vanishing : ∀ A (r : ℕ),
    (∀ H : FinSubgroup, L_fin A H) → ∀ H : FinSubgroup, L_fin (suspPow r A) H
  susp_deg_equiv : ∀ A (r : ℕ), L_deg A (r : ℤ) ≃+ L_deg (suspPow r A) 0
  /-- Four-periodicity `L_{r + 4}(ℓ^1(G, A)) ≃ L_r(ℓ^1(G, A))` (Section 2 & 3.3). -/
  four_periodic : ∀ A (r : ℤ), L_deg A (r + 4) ≃+ L_deg A r

attribute [instance] VanishingTransferInput.instGroupG
attribute [instance] VanishingTransferInput.instAddGroupDeg

/-! ### Section 4.2: Induction from a finite subgroup (Lemma 4.1) and countable case (Prop. 4.2) -/

/-- Explicit inputs for Lemma 4.1 (`asmb_{G, Ind_H^G B}` is an equivalence for finite `H ≤ G`),
modeling the transport-category coset comparison and left Kan extension with no division by `|H|`. -/
structure InductionInput (𝒞 : Type*) [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] where
  src_H : 𝒞
  tgt_H : 𝒞
  src_G : 𝒞
  tgt_G : 𝒞
  asmb_H : src_H ⟶ tgt_H
  asmb_G : src_G ⟶ tgt_G
  comp_src : src_H ⟶ src_G
  comp_tgt : tgt_H ⟶ tgt_G
  /-- Naturality of the induction comparison map from `H` to `G`. -/
  comm : comp_src ≫ asmb_G = asmb_H ≫ comp_tgt
  /-- Left Kan extension from `Or(H)` to `Or_Fin(G)` has terminal object `H/H`, so `asmb_H` is an iso. -/
  asmb_H_iso : IsIso asmb_H
  /-- Coset expansion + cofinal enlargement + matrix corner equivalence (Lemma 2.1) on orbits. -/
  comp_src_iso : IsIso comp_src
  /-- Same coset comparison on the terminal orbit `G/G`. -/
  comp_tgt_iso : IsIso comp_tgt

/-- Explicit inputs for Proposition 4.2 (Theorem 1.2 for countable discrete `G` and separable
complex `G`-`C^*`-algebra `A`) via the Meyer–Nest localization triangle `ΣN → P → A → N`,
universally quantified over all compact-induction generators for `P` and all finitely generated
subgroups `K ≤ G` for `N`. -/
structure CountableAssemblyInput (𝒞 : Type*) [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] where
  SepGCStar : Type
  src : SepGCStar → 𝒞
  tgt : SepGCStar → 𝒞
  asmb : ∀ A : SepGCStar, src A ⟶ tgt A
  cofib : SepGCStar → 𝒞
  /-- `asmb A` is an equivalence iff its cofiber `D(A)` is zero. -/
  isIso_of_zero_cofib : ∀ A, IsZeroSpectrum (cofib A) → IsIso (asmb A)
  zero_cofib_of_isIso : ∀ A, IsIso (asmb A) → IsZeroSpectrum (cofib A)
  /-- Meyer–Nest decomposition [MN06, Prop. 4.6 & Thm. 4.7]: `ΣN → P → A → N`. -/
  projPart : SepGCStar → SepGCStar
  nullPart : SepGCStar → SepGCStar
  /-- Exactness of `D` on the Meyer–Nest triangle: `D(P) = 0 ∧ D(N) = 0 → D(A) = 0`. -/
  cofib_exact_triangle : ∀ A,
    IsZeroSpectrum (cofib (projPart A)) →
    IsZeroSpectrum (cofib (nullPart A)) →
    IsZeroSpectrum (cofib A)
  /-- All compact (finite-subgroup) induction generators of the localizing subcategory containing `P`. -/
  IndGen : SepGCStar → Type
  ind_witness : ∀ A, IndGen A → InductionInput 𝒞
  localizing_from_all_inductions : ∀ A,
    (∀ i : IndGen A, IsIso (ind_witness A i).asmb_G) →
    IsZeroSpectrum (cofib (projPart A))
  /-- All finitely generated subgroups `K ≤ G` used to prove `L(ℓ^1(G, N)) = 0` via dense union. -/
  FGSubgroup : Type
  vanish_witness : FGSubgroup → VanishingTransferInput
  restricted_null : SepGCStar → ∀ (K : FGSubgroup), (vanish_witness K).SepAlg
  vanish_finite_hyp : ∀ A (K : FGSubgroup) (H : (vanish_witness K).FinSubgroup),
    (vanish_witness K).L_fin (restricted_null A K) H
  null_zero_of_all_fg_vanishing : ∀ A,
    (∀ K : FGSubgroup, ∀ (r : ℤ) (x : (vanish_witness K).L_deg (restricted_null A K) r), x = 0) →
    IsZeroSpectrum (cofib (nullPart A))

/-! ### Section 5.1 & 5.2: Arbitrary groups and real/complex coefficients (Theorem 1.2) -/

/-- Explicit system for Theorem 1.2: completed assembly `asmb_{G, A}` for arbitrary discrete
groups `G` (no countability hypothesis) and arbitrary complex or real `G`-`C^*`-algebras `A`
(no separability or unitality hypothesis). -/
structure CompletedAssemblySystem (𝒞 : Type*) [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] where
  ComplexGCStar : (G : Type) → [Group G] → Type
  RealGCStar : (G : Type) → [Group G] → Type
  srcComplex : ∀ (G : Type) [Group G], ComplexGCStar G → 𝒞
  tgtComplex : ∀ (G : Type) [Group G], ComplexGCStar G → 𝒞
  asmComplex : ∀ (G : Type) [Group G] (A : ComplexGCStar G),
    srcComplex G A ⟶ tgtComplex G A
  srcReal : ∀ (G : Type) [Group G], RealGCStar G → 𝒞
  tgtReal : ∀ (G : Type) [Group G], RealGCStar G → 𝒞
  asmReal : ∀ (G : Type) [Group G] (A : RealGCStar G),
    srcReal G A ⟶ tgtReal G A
  /-- Nonempty directed system of countable-subgroup / separable-invariant-subalgebra stages
  `(K, B)` approximating `(G, A)` (Section 5.1). -/
  StageIdx : ∀ (G : Type) [Group G], ComplexGCStar G → Type
  stageNonempty : ∀ (G : Type) [Group G] (A : ComplexGCStar G), Nonempty (StageIdx G A)
  stageInput : ∀ (G : Type) [Group G] (A : ComplexGCStar G),
    StageIdx G A → CountableAssemblyInput 𝒞
  stageAlg : ∀ (G : Type) [Group G] (A : ComplexGCStar G) (i : StageIdx G A),
    (stageInput G A i).SepGCStar
  /-- Separate filtered-colimit identifications on sources (simplicial replacement) and targets
  (`ℓ^1(G, A)` algebraic filtered union), plus preservation of equivalences under filtered colimits. -/
  IsFilteredColimObj : (ι : Type) → (ι → 𝒞) → 𝒞 → Prop
  source_colim : ∀ (G : Type) [Group G] (A : ComplexGCStar G),
    IsFilteredColimObj (StageIdx G A)
      (fun i => (stageInput G A i).src (stageAlg G A i)) (srcComplex G A)
  target_colim : ∀ (G : Type) [Group G] (A : ComplexGCStar G),
    IsFilteredColimObj (StageIdx G A)
      (fun i => (stageInput G A i).tgt (stageAlg G A i)) (tgtComplex G A)
  isIso_of_stage_isIso : ∀ (G : Type) [Group G] (A : ComplexGCStar G),
    Nonempty (StageIdx G A) →
    IsFilteredColimObj (StageIdx G A)
      (fun i => (stageInput G A i).src (stageAlg G A i)) (srcComplex G A) →
    IsFilteredColimObj (StageIdx G A)
      (fun i => (stageInput G A i).tgt (stageAlg G A i)) (tgtComplex G A) →
    (∀ i : StageIdx G A, IsIso ((stageInput G A i).asmb (stageAlg G A i))) →
    IsIso (asmComplex G A)
  /-- Complexification `A ↦ A_ℂ = A ⊗_ℝ ℂ` and realification `r(a + ib) = [[a, -b], [b, a]]`
  on the entire transport diagram (Section 5.2, following [LN18, Proposition 5.3]). -/
  complexifyAlg : ∀ (G : Type) [Group G], RealGCStar G → ComplexGCStar G
  c_src : ∀ (G : Type) [Group G] (A : RealGCStar G),
    srcReal G A ⟶ srcComplex G (complexifyAlg G A)
  c_tgt : ∀ (G : Type) [Group G] (A : RealGCStar G),
    tgtReal G A ⟶ tgtComplex G (complexifyAlg G A)
  r_src : ∀ (G : Type) [Group G] (A : RealGCStar G),
    srcComplex G (complexifyAlg G A) ⟶ srcReal G A
  r_tgt : ∀ (G : Type) [Group G] (A : RealGCStar G),
    tgtComplex G (complexifyAlg G A) ⟶ tgtReal G A
  c_natural : ∀ (G : Type) [Group G] (A : RealGCStar G),
    asmReal G A ≫ c_tgt G A = c_src G A ≫ asmComplex G (complexifyAlg G A)
  r_natural : ∀ (G : Type) [Group G] (A : RealGCStar G),
    asmComplex G (complexifyAlg G A) ≫ r_tgt G A = r_src G A ≫ asmReal G A
  rc_src_double : ∀ (G : Type) [Group G] (A : RealGCStar G),
    c_src G A ≫ r_src G A = 𝟙 (srcReal G A) + 𝟙 (srcReal G A)
  rc_tgt_double : ∀ (G : Type) [Group G] (A : RealGCStar G),
    c_tgt G A ≫ r_tgt G A = 𝟙 (tgtReal G A) + 𝟙 (tgtReal G A)

/-! ### Section 5.3: Farrell–Jones assembly away from two (Theorem 1.1) -/

/-- Completed source `D^1(G, F)` for trivial action on `F ∈ {ℝ, ℂ}`. -/
def CompletedAssemblySystem.trivSrc {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (C : CompletedAssemblySystem 𝒞)
    (G : Type) [Group G] (trivR : C.RealGCStar G) (trivC : C.ComplexGCStar G) :
    ScalarField → 𝒞
  | .real => C.srcReal G trivR
  | .complex => C.srcComplex G trivC

/-- Completed target `L(ℓ^1(G, F))` for trivial action on `F ∈ {ℝ, ℂ}`. -/
def CompletedAssemblySystem.trivTgt {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (C : CompletedAssemblySystem 𝒞)
    (G : Type) [Group G] (trivR : C.RealGCStar G) (trivC : C.ComplexGCStar G) :
    ScalarField → 𝒞
  | .real => C.tgtReal G trivR
  | .complex => C.tgtComplex G trivC

/-- Completed assembly `asmb_{G, F}` for trivial action on `F ∈ {ℝ, ℂ}`. -/
def CompletedAssemblySystem.trivAsm {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (C : CompletedAssemblySystem 𝒞)
    (G : Type) [Group G] (trivR : C.RealGCStar G) (trivC : C.ComplexGCStar G) :
    (F : ScalarField) → C.trivSrc G trivR trivC F ⟶ C.trivTgt G trivR trivC F
  | .real => C.asmReal G trivR
  | .complex => C.asmComplex G trivC

/-- Explicit diagram system for Theorem 1.1, strictly separating the algebraic target `L^q(RG)`
from the completed target `L(ℓ^1(G, F))` and working in the `2`-inverted homotopy category `𝒞`. -/
structure FJAssemblySystem (𝒞 : Type*) [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] where
  completed : CompletedAssemblySystem 𝒞
  trivReal : ∀ (G : Type) [Group G], completed.RealGCStar G
  trivComplex : ∀ (G : Type) [Group G], completed.ComplexGCStar G
  /-- Source `D_{VCyc}(G, R) = H^G(E_{VCyc} G; L^{q,⟨-∞⟩}_R)`. -/
  D_VC : ∀ (G : Type) [Group G], CoeffRing → 𝒞
  /-- Source `D_{Fin}(G, R) = H^G(E_{Fin} G; L^{q,⟨-∞⟩}_R)`. -/
  D_Fin : ∀ (G : Type) [Group G], CoeffRing → 𝒞
  /-- Algebraic target `L^{q,⟨-∞⟩}(RG)` (distinct from the completed target!). -/
  L_alg : ∀ (G : Type) [Group G], CoeffRing → 𝒞
  /-- Farrell–Jones assembly map `α_{G, R} : D_{VCyc}(G, R) → L^{q,⟨-∞⟩}(RG)`. -/
  alpha : ∀ (G : Type) [Group G] (R : CoeffRing), D_VC G R ⟶ L_alg G R
  /-- Relative assembly `u : D_{Fin}(G, R) → D_{VCyc}(G, R)` (iso away from 2, [LR05, Prop. 2.21],
  [Luc19, Thm. 11.2(7)]). -/
  u : ∀ (G : Type) [Group G] (R : CoeffRing), D_Fin G R ⟶ D_VC G R
  u_isIso : ∀ (G : Type) [Group G] (R : CoeffRing), IsIso (u G R)
  /-- Finite-stabilizer comparison `v : D_{Fin}(G, R) → D^1(G, F)` (iso away from 2 via
  Rothenberg sequences [LR05, Rem. 1.40], Ranicki Props. 22.33–22.34, Lück–Schick §5). -/
  v : ∀ (G : Type) [Group G] (R : CoeffRing),
    D_Fin G R ⟶ completed.trivSrc G (trivReal G) (trivComplex G) R.completionField
  v_isIso : ∀ (G : Type) [Group G] (R : CoeffRing), IsIso (v G R)
  /-- Completion + change-of-scalars + decoration/symmetrization map `j : L^q(RG) → L(ℓ^1(G, F))`. -/
  j : ∀ (G : Type) [Group G] (R : CoeffRing),
    L_alg G R ⟶ completed.trivTgt G (trivReal G) (trivComplex G) R.completionField
  /-- Commutativity of the Section 5.3 diagram: `u ≫ α_{G,R} ≫ j = v ≫ asmb_{G,F}`. -/
  diagram_comm : ∀ (G : Type) [Group G] (R : CoeffRing),
    u G R ≫ alpha G R ≫ j G R =
      v G R ≫ completed.trivAsm G (trivReal G) (trivComplex G) R.completionField
  /-- For torsion-free `G`, `BG_+ ∧ L^q(ℤ)` identifies with `D_{Fin}(G, ℤ)`. -/
  BG_L_Z : ∀ (G : Type) [Group G], 𝒞
  tf_equiv : ∀ (G : Type) [Group G],
    (∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) →
    (BG_L_Z G ⟶ D_Fin G .int)
  tf_equiv_isIso : ∀ (G : Type) [Group G]
    (htf : ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1),
    IsIso (tf_equiv G htf)

/-- Completed target `L(ℓ^1(G, F))` in an `FJAssemblySystem` (distinct from `L_alg G R`). -/
def FJAssemblySystem.L_comp {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (S : FJAssemblySystem 𝒞)
    (G : Type) [Group G] (F : ScalarField) : 𝒞 :=
  S.completed.trivTgt G (S.trivReal G) (S.trivComplex G) F

/-- The integral Novikov assembly map `BG_+ ∧ L^q(ℤ) → L^q(ℤG)` for torsion-free `G`. -/
def FJAssemblySystem.novikovMap {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (S : FJAssemblySystem 𝒞) (G : Type) [Group G]
    (htf : ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) :
    S.BG_L_Z G ⟶ S.L_alg G .int :=
  S.tf_equiv G htf ≫ S.u G .int ≫ S.alpha G .int

/-- Localization away from `2` induced on an additive group homomorphism `f : A →+ B`,
sending `x / s ↦ f(x) / s` in `LocalizedModule (Submonoid.powers 2)`. -/
def locAway2Map {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (x : LocalizedModule (Submonoid.powers (2 : ℤ)) A) :
    LocalizedModule (Submonoid.powers (2 : ℤ)) B :=
  LocalizedModule.liftOn x
    (fun p => LocalizedModule.mk (f p.1) p.2)
    (by
      intro p q h
      rcases h with ⟨u, hu⟩
      rw [LocalizedModule.mk_eq]
      refine ⟨u, ?_⟩
      change u.1 • (q.2.1 • f p.1) = u.1 • (p.2.1 • f q.1)
      have h' : f (u.1 • (q.2.1 • p.1)) = f (u.1 • (p.2.1 • q.1)) := congrArg f hu
      simpa only [map_zsmul] using h')

/-! ### Section 5.4: Normal invariants of aspherical manifolds (Corollary 1.3) -/

/-- Explicit surgery-theoretic inputs for Corollary 1.3 on an orientation-preserving homotopy
equivalence `f : N → M` of closed connected oriented aspherical topological `n`-manifolds
(`n ≥ 5`) with fundamental group `π`. -/
structure NormalInvariantInput (𝒞 : Type*) [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] where
  fj : FJAssemblySystem 𝒞
  dim : ℕ
  dim_ge_five : 5 ≤ dim
  π : Type
  [instGroupPi : Group π]
  /-- Asphericity of a closed topological manifold forces `π = π_1(M)` to be torsion-free. -/
  pi_torsion_free : ∀ g : π, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1
  /-- `1`-connective quadratic `L`-homology `H_n(M; P⟨1⟩)` carrying the additive normal invariant. -/
  H_n_conn : Type
  [instAddConn : AddCommGroup H_n_conn]
  /-- Periodic homology `H_n(M; P)` and `H_n(Bπ; P)` and algebraic surgery group `L_n^{q,⟨-∞⟩}(ℤπ)`. -/
  H_n_per : Type
  [instAddPer : AddCommGroup H_n_per]
  H_n_Bpi : Type
  [instAddBpi : AddCommGroup H_n_Bpi]
  L_n_Zpi : Type
  [instAddLZpi : AddCommGroup L_n_Zpi]
  /-- The additive surgery normal invariant `t(f) ∈ H_n(M; P⟨1⟩)` [Ran07, Prop. 1.1]. -/
  t_f : H_n_conn
  /-- Connective-cover map `H_n(M; P⟨1⟩) → H_n(M; P)`, injective in degree `n` since
  `H_{n+1}(M; P/P⟨1⟩) = 0` for a closed `n`-manifold. -/
  conn_map : H_n_conn →+ H_n_per
  conn_map_inj : Function.Injective conn_map
  /-- Asphericity identification `M ≃ Bπ` on periodic homology. -/
  asph_equiv : H_n_per ≃+ H_n_Bpi
  /-- Periodic surgery assembly in degree `n` (ultimate decoration). -/
  per_asmb : H_n_Bpi →+ L_n_Zpi
  /-- Vanishing of the homotopy-decoration assembly of a homotopy equivalence
  [Ran92, Def. 18.1 & Prop. 18.3], passed to ultimate decoration [HP04, §10; Luc19, §7.3]. -/
  asmb_vanishes : per_asmb (asph_equiv (conn_map t_f)) = 0
  /-- Passage from spectrum split injectivity (Theorem 1.1(c)) to injectivity of `per_asmb`
  after inverting `2` (`LocalizedModule (Submonoid.powers (2 : ℤ))`). -/
  loc_asmb_inj_of_split :
    (∃ r : fj.L_alg π .int ⟶ fj.BG_L_Z π, fj.novikovMap π pi_torsion_free ≫ r = 𝟙 _) →
    Function.Injective (locAway2Map per_asmb)

attribute [instance] NormalInvariantInput.instGroupPi
attribute [instance] NormalInvariantInput.instAddConn
attribute [instance] NormalInvariantInput.instAddPer
attribute [instance] NormalInvariantInput.instAddBpi
attribute [instance] NormalInvariantInput.instAddLZpi

end FarrellJonesAwayFrom2
