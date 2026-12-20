-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FarrellJonesAwayFrom2.Defs.SpectraAndAssembly

@[expose] public section

namespace FarrellJonesAwayFrom2

open CategoryTheory

/-- In a `2`-inverted preadditive category, `half 0 = 0`. -/
lemma half_zero {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [TwoInvertedCategory 𝒞]
    {X Y : 𝒞} :
    TwoInvertedCategory.half (0 : X ⟶ Y) = 0 := by
  have h := TwoInvertedCategory.half_two_mul (0 : X ⟶ Y)
  rwa [add_zero] at h

/-- In a `2`-inverted preadditive category, any object whose identity is `2`-torsion is zero. -/
lemma isZero_of_double_id_eq_zero {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] {X : 𝒞} (h : 𝟙 X + 𝟙 X = 0) :
    IsZeroSpectrum X := by
  unfold IsZeroSpectrum
  calc
    𝟙 X = TwoInvertedCategory.half (𝟙 X + 𝟙 X) :=
      (TwoInvertedCategory.half_two_mul (𝟙 X)).symm
    _ = TwoInvertedCategory.half (0 : X ⟶ X) := by rw [h]
    _ = 0 := half_zero

/-- Lemma 2.1: proof of the six localized properties of `L = L[1/2]` on Banach `*`-algebras,
using the compatible augmentation-amplification square from `0 → A → A^+ → F → 0` to
`0 → M_n(A) → M_n(A^+) → M_n(F) → 0` for corner invariance. -/
theorem banach_ltheory_properties_proof {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (I : BanachLTheoryInput 𝒞) :
    (∀ {A B}, I.HomotopyEquiv A B → Nonempty (I.L A ≅ I.L B)) ∧
    (∀ {J B D}, I.ExactSeq J B D → I.FiberSeq (I.L J) (I.L B) (I.L D)) ∧
    (∀ {A B} (h : I.CornerIncl A B), IsIso (I.cornerMap h)) ∧
    (∀ {ι} {f : ι → I.BanachAlg} {B},
      I.DenseDirectedUnion ι f B → I.IsColim ι (fun i => I.L (f i)) (I.L B)) ∧
    (∀ {ι} {f : ι → I.BanachAlg} {B},
      I.C0Sum ι f B → I.IsCoprod ι (fun i => I.L (f i)) (I.L B)) ∧
    (∀ B, Nonempty (I.L (I.Susp B) ≅ I.Loop (I.L B))) := by
  have hexc : ∀ {J B D}, I.ExactSeq J B D → I.FiberSeq (I.L J) (I.L B) (I.L D) := by
    intro J B D h
    exact I.excision_of_zero_defect h (isZero_of_double_id_eq_zero (I.excision_defect_two_killed h))
  refine ⟨fun h => I.lns_homotopy_inv h, hexc, ?_, fun h => I.dense_union_colim h, ?_, ?_⟩
  · intro A B hcorner
    exact I.corner_fiber_isIso hcorner
      (hexc (I.aug_exact A))
      (hexc (I.amp_aug_exact hcorner))
      (I.unital_morita_middle hcorner)
      (I.unital_morita_scalar hcorner)
  · intro ι f B hc0
    rcases I.c0sum_as_dense_union hc0 with ⟨κ, g, hdense, hcop⟩
    exact hcop (I.dense_union_colim hdense)
  · intro B
    exact I.fiber_of_zero_middle (hexc (I.cone_exact B)) (I.cone_contractible B)

/-- Lemma 2.2: proof of the `KK^G` homological extension (separating Meyer Thm. 6.6 additive
extension from mapping-cone exactness) and invertibility of the actual pointwise-evaluation
morphism `evalSuspMap A`. -/
theorem kk_homological_extension_proof {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (I : KKExtensionInput 𝒞) :
    I.ExtendsToHomologicalKKG I.crossed ∧
    ∀ A : I.SepGCStar,
      IsIso (I.evalSuspMap A) ∧
      Nonempty (I.banach.L (I.banach.Susp (I.crossed A)) ≅ I.banach.Loop (I.banach.L (I.crossed A))) := by
  rcases banach_ltheory_properties_proof I.banach with
    ⟨hhom, hexc, hcorner, hdense, hc0, hsusp⟩
  constructor
  · exact I.homological_of_additive_and_cones I.crossed
      (I.meyer_thm_6_6_additive I.crossed
        (I.crossed_split_exact hexc)
        (I.crossed_homotopy hhom)
        (I.crossed_stability hcorner hdense)
        (I.crossed_countable_sums hc0))
      (I.crossed_mapping_cone_exact hexc)
  · intro A
    exact ⟨I.eval_susp_isIso_of_cones A
      (hexc (I.coeff_cone_exact A))
      (hexc (I.banach.cone_exact (I.crossed A)))
      (I.coeff_cone_zero A)
      (I.banach.cone_contractible (I.crossed A)),
      hsusp (I.crossed A)⟩

end FarrellJonesAwayFrom2
