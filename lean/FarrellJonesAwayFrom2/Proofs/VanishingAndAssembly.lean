-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FarrellJonesAwayFrom2.Defs.SpectraAndAssembly

@[expose] public section

namespace FarrellJonesAwayFrom2

open CategoryTheory

/-- Degree-zero vanishing deduction for a single separable complex `G`-`C^*`-algebra from
per-form Gu v2 Theorem 1.4, per-form Bott multiplier and integral clutching, and `ℤ[1/2]`-spanning. -/
lemma vanishing_deg_zero_proof {FinSubgroup : Type} {L_fin : FinSubgroup → Prop}
    {L0_I : Type*} [AddCommGroup L0_I]
    (D : VanishingDegZeroData L_fin L0_I)
    (hfin : ∀ H : FinSubgroup, L_fin H) :
    ∀ x : L0_I, x = 0 := by
  let Fix : AddSubgroup D.L0_B_loc :=
    { carrier := {x : D.L0_B_loc | D.iotaEps_loc x = x}
      zero_mem' := map_zero D.iotaEps_loc
      add_mem' := by
        intro a b ha hb
        change D.iotaEps_loc (a + b) = a + b
        rw [map_add, ha, hb]
      neg_mem' := by
        intro a ha
        change D.iotaEps_loc (-a) = -a
        rw [map_neg, ha] }
  have hforms : ∀ q : D.IntegralForm, D.toLoc (D.formClass q) ∈ Fix := by
    intro q
    change D.iotaEps_loc (D.toLoc (D.formClass q)) = D.toLoc (D.formClass q)
    let gq := D.gu_transfer q
    let cq := D.clutchData q
    have hD : ∀ y : cq.L0_D, cq.iotaEps_D y = y := cq.finite_stab_vanishing hfin
    have hPw : D.iotaEps_loc (D.toLoc gq.Pw) = D.toLoc gq.Pw := by
      apply cq.bottMul_injective
      calc
        cq.bottMul (D.iotaEps_loc (D.toLoc gq.Pw))
            = cq.iotaEps_SigmaB (cq.bottMul (D.toLoc gq.Pw)) :=
              (cq.bottMul_comm_iotaEps (D.toLoc gq.Pw)).symm
        _ = cq.iotaEps_SigmaB (cq.rhoExtend cq.clutchClass) := by
              rw [cq.integral_clutching_identity]
        _ = cq.rhoExtend (cq.iotaEps_D cq.clutchClass) :=
              cq.rhoExtend_comm_iotaEps cq.clutchClass
        _ = cq.rhoExtend cq.clutchClass := by
              rw [hD cq.clutchClass]
        _ = cq.bottMul (D.toLoc gq.Pw) :=
              cq.integral_clutching_identity
    have hE0 : D.iotaEps_loc (D.toLoc gq.E0) = D.toLoc gq.E0 := by
      rw [D.toLoc_comm_iotaEps, gq.E0_scalar]
    have htwo : (2 : ℤ) • (D.iotaEps_loc (D.toLoc (D.formClass q)) - D.toLoc (D.formClass q)) = 0 := by
      have hid_loc : D.toLoc gq.Pw - D.toLoc gq.E0 = (2 : ℤ) • D.toLoc (D.formClass q) := by
        rw [← map_sub, gq.gu_v2_thm_1_4_identity, map_zsmul]
      have hmap : D.iotaEps_loc (D.toLoc gq.Pw - D.toLoc gq.E0) =
          D.toLoc gq.Pw - D.toLoc gq.E0 := by
        rw [map_sub, hPw, hE0]
      rw [hid_loc, map_zsmul] at hmap
      rw [smul_sub, hmap, sub_self]
    exact sub_eq_zero.mp (D.no_two_torsion_loc _ htwo)
  have hdiv2 : ∀ y : D.L0_B_loc, (2 : ℤ) • y ∈ Fix → y ∈ Fix := by
    intro y hy
    change D.iotaEps_loc y = y
    have htwo : (2 : ℤ) • (D.iotaEps_loc y - y) = 0 := by
      rw [smul_sub, ← map_zsmul]
      exact sub_eq_zero.mpr hy
    exact sub_eq_zero.mp (D.no_two_torsion_loc _ htwo)
  have hall : ∀ x : D.L0_B_loc, D.iotaEps_loc x = x :=
    D.forms_span_over_Z_half Fix hforms hdiv2
  intro x
  apply D.L0_I_embeds_inj
  calc
    D.L0_I_embeds x = D.iotaEps_loc (D.L0_I_embeds x) := (hall (D.L0_I_embeds x)).symm
    _ = 0 := D.L0_I_in_ker x
    _ = D.L0_I_embeds 0 := (map_zero D.L0_I_embeds).symm

private lemma eq_zero_of_deg_eq {F : ℤ → Type*} [∀ r, AddCommGroup (F r)]
    {a b : ℤ} (h : a = b) (hb : ∀ y : F b, y = 0) (x : F a) : x = 0 := by
  subst h
  exact hb x

/-- Four-periodicity shift by `4 * k`. -/
lemma four_periodic_shift (I : VanishingTransferInput) (A : I.SepAlg) (r : ℤ) :
    ∀ k : ℕ, (∀ y : I.L_deg A (r + (4 : ℤ) * (k : ℤ)), y = 0) → ∀ x : I.L_deg A r, x = 0 := by
  intro k
  induction k generalizing r with
  | zero =>
    intro h x
    exact eq_zero_of_deg_eq (a := r) (b := r + (4 : ℤ) * ((0 : ℕ) : ℤ)) (by omega) h x
  | succ k ih =>
    intro h x
    apply (I.four_periodic A r).symm.injective
    rw [map_zero]
    apply ih (r + 4)
    intro y
    exact eq_zero_of_deg_eq (by push_cast; omega) h y

/-- Proposition 3.1: proof of vanishing for finitely generated `G` and separable complex `A`
in every degree `r ∈ ℤ`, applying the degree-zero transfer proof to each suspension `C_0(ℝ^n, A)`
and extending to negative degrees by `4`-periodicity. -/
theorem vanishing_finitely_generated_proof (I : VanishingTransferInput) (A : I.SepAlg)
    (hfin : ∀ H : I.FinSubgroup, I.L_fin A H) :
    ∀ (r : ℤ) (x : I.L_deg A r), x = 0 := by
  have hnonneg : ∀ (n : ℕ) (x : I.L_deg A (n : ℤ)), x = 0 := by
    intro n x
    have hfin_n : ∀ H : I.FinSubgroup, I.L_fin (I.suspPow n A) H :=
      I.susp_preserves_fin_vanishing A n hfin
    have hzero_n : ∀ y : I.L_deg (I.suspPow n A) 0, y = 0 :=
      vanishing_deg_zero_proof (I.degZero (I.suspPow n A)) hfin_n
    apply (I.susp_deg_equiv A n).injective
    rw [map_zero]
    exact hzero_n _
  intro r x
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 0 ≤ r + (4 : ℤ) * (k : ℤ) := by
    refine ⟨r.natAbs, ?_⟩
    omega
  apply four_periodic_shift I A r k
  intro y
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk
  exact eq_zero_of_deg_eq hn (hnonneg n) y

/-- Lemma 4.1: proof that `asmb_{G, Ind_H^G B}` is an equivalence for finite `H ≤ G`. -/
theorem induction_assembly_equiv_proof {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (I : InductionInput 𝒞) :
    IsIso I.asmb_G := by
  have : IsIso I.comp_src := I.comp_src_iso
  have : IsIso I.asmb_H := I.asmb_H_iso
  have : IsIso I.comp_tgt := I.comp_tgt_iso
  have heq : I.asmb_G = inv I.comp_src ≫ I.asmb_H ≫ I.comp_tgt := by
    rw [IsIso.eq_inv_comp, I.comm]
  rw [heq]
  infer_instance

/-- Proposition 4.2: proof of Theorem 1.2 for countable `G` and separable complex `A`,
quantifying over all compact-induction generators for `P` and all finitely generated subgroups
`K ≤ G` for `N`. -/
theorem countable_separable_assembly_equiv_proof {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (I : CountableAssemblyInput 𝒞) (A : I.SepGCStar) :
    IsIso (I.asmb A) := by
  have hP : IsZeroSpectrum (I.cofib (I.projPart A)) :=
    I.localizing_from_all_inductions A fun i =>
      induction_assembly_equiv_proof (I.ind_witness A i)
  have hN : IsZeroSpectrum (I.cofib (I.nullPart A)) :=
    I.null_zero_of_all_fg_vanishing A fun K =>
      vanishing_finitely_generated_proof
        (I.vanish_witness K) (I.restricted_null A K) (I.vanish_finite_hyp A K)
  exact I.isIso_of_zero_cofib A (I.cofib_exact_triangle A hP hN)

end FarrellJonesAwayFrom2
