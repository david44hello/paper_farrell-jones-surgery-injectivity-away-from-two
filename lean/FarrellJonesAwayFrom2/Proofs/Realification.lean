-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FarrellJonesAwayFrom2.Defs.AlgebraicCore
public import FarrellJonesAwayFrom2.Defs.SpectraAndAssembly

@[expose] public section

namespace FarrellJonesAwayFrom2

open CategoryTheory

private lemma complexify_one_re {A : Type*} [Zero A] [One A] : (1 : Complexify A).re = 1 := rfl
private lemma complexify_one_im {A : Type*} [Zero A] [One A] : (1 : Complexify A).im = 0 := rfl
private lemma complexify_add_re {A : Type*} [Add A] (z w : Complexify A) : (z + w).re = z.re + w.re := rfl
private lemma complexify_add_im {A : Type*} [Add A] (z w : Complexify A) : (z + w).im = z.im + w.im := rfl
private lemma complexify_mul_re {A : Type*} [Mul A] [Add A] [Sub A] (z w : Complexify A) :
    (z * w).re = z.re * w.re - z.im * w.im := rfl
private lemma complexify_mul_im {A : Type*} [Mul A] [Add A] [Sub A] (z w : Complexify A) :
    (z * w).im = z.re * w.im + z.im * w.re := rfl
private lemma complexify_star_re {A : Type*} [Star A] [Neg A] (z : Complexify A) :
    (star z).re = star z.re := rfl
private lemma complexify_star_im {A : Type*} [Star A] [Neg A] (z : Complexify A) :
    (star z).im = -star z.im := rfl

/-- Section 5.2 (Realification 2×2 matrix algebra): proof. -/
theorem realify_star_ring_hom_and_double_proof {A : Type*} [Ring A] [StarRing A] :
    Function.Injective (realifyMatrix (A := A)) ∧
    realifyMatrix (1 : Complexify A) = 1 ∧
    (∀ z w : Complexify A, realifyMatrix (z + w) = realifyMatrix z + realifyMatrix w) ∧
    (∀ z w : Complexify A, realifyMatrix (z * w) = realifyMatrix z * realifyMatrix w) ∧
    (∀ z : Complexify A, realifyMatrix (star z) = (realifyMatrix z).conjTranspose) ∧
    (∀ a : A, realifyMatrix (complexifyIncl a) = Matrix.diagonal ![a, a]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z w h
    have h00 : (realifyMatrix z) 0 0 = (realifyMatrix w) 0 0 := congrFun (congrFun h 0) 0
    have h10 : (realifyMatrix z) 1 0 = (realifyMatrix w) 1 0 := congrFun (congrFun h 1) 0
    simp only [realifyMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h10
    exact Complexify.ext h00 h10
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realifyMatrix, complexify_one_re, complexify_one_im]
  · intro z w
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realifyMatrix, complexify_add_re, complexify_add_im, add_comm]
  · intro z w
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realifyMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        complexify_mul_re, complexify_mul_im, sub_eq_add_neg, add_comm]
  · intro z
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realifyMatrix, Matrix.conjTranspose_apply, complexify_star_re, complexify_star_im,
        star_neg]
  · intro a
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realifyMatrix, complexifyIncl]

/-- Section 5.2 (Abstract realification two-sided inverse): proof. -/
theorem realification_two_sided_inverse_proof {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞]
    {SR TR SC TC : 𝒞}
    (asmR : SR ⟶ TR) (asmC : SC ⟶ TC) [IsIso asmC]
    (cS : SR ⟶ SC) (cT : TR ⟶ TC) (rS : SC ⟶ SR) (rT : TC ⟶ TR)
    (hc : asmR ≫ cT = cS ≫ asmC)
    (hr : asmC ≫ rT = rS ≫ asmR)
    (hrcS : cS ≫ rS = 𝟙 SR + 𝟙 SR)
    (hrcT : cT ≫ rT = 𝟙 TR + 𝟙 TR) :
    let invR : TR ⟶ SR := TwoInvertedCategory.half (cT ≫ inv asmC ≫ rS)
    asmR ≫ invR = 𝟙 SR ∧ invR ≫ asmR = 𝟙 TR := by
  dsimp only
  constructor
  · calc
      asmR ≫ TwoInvertedCategory.half (cT ≫ inv asmC ≫ rS)
          = TwoInvertedCategory.half (asmR ≫ (cT ≫ inv asmC ≫ rS)) :=
            TwoInvertedCategory.comp_half _ _
      _ = TwoInvertedCategory.half ((asmR ≫ cT) ≫ inv asmC ≫ rS) := by
            simp only [Category.assoc]
      _ = TwoInvertedCategory.half ((cS ≫ asmC) ≫ inv asmC ≫ rS) := by
            rw [hc]
      _ = TwoInvertedCategory.half (cS ≫ (asmC ≫ inv asmC) ≫ rS) := by
            simp only [Category.assoc]
      _ = TwoInvertedCategory.half (cS ≫ rS) := by
            simp only [IsIso.hom_inv_id, Category.id_comp]
      _ = TwoInvertedCategory.half (𝟙 SR + 𝟙 SR) := by
            rw [hrcS]
      _ = 𝟙 SR := TwoInvertedCategory.half_two_mul (𝟙 SR)
  · calc
      TwoInvertedCategory.half (cT ≫ inv asmC ≫ rS) ≫ asmR
          = TwoInvertedCategory.half ((cT ≫ inv asmC ≫ rS) ≫ asmR) :=
            TwoInvertedCategory.half_comp _ _
      _ = TwoInvertedCategory.half (cT ≫ inv asmC ≫ (rS ≫ asmR)) := by
            simp only [Category.assoc]
      _ = TwoInvertedCategory.half (cT ≫ inv asmC ≫ (asmC ≫ rT)) := by
            rw [← hr]
      _ = TwoInvertedCategory.half (cT ≫ (inv asmC ≫ asmC) ≫ rT) := by
            simp only [Category.assoc]
      _ = TwoInvertedCategory.half (cT ≫ rT) := by
            simp only [IsIso.inv_hom_id, Category.id_comp]
      _ = TwoInvertedCategory.half (𝟙 TR + 𝟙 TR) := by
            rw [hrcT]
      _ = 𝟙 TR := TwoInvertedCategory.half_two_mul (𝟙 TR)

end FarrellJonesAwayFrom2
