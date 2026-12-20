-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FarrellJonesAwayFrom2.Defs.SpectraAndAssembly
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace FarrellJonesAwayFrom2

open CategoryTheory

/-! ### Concrete `2`-inverted preadditive category `RatMatCat` for non-vacuity witnesses -/

/-- Finite-dimensional `ℚ`-vector space dimension objects `n : ℕ` with `n × m` rational matrices
(composing left-to-right via matrix multiplication `f ≫ g = f * g`). -/
structure RatMatCat where
  dim : ℕ

instance : Category RatMatCat where
  Hom X Y := Matrix (Fin X.dim) (Fin Y.dim) ℚ
  id X := (1 : Matrix (Fin X.dim) (Fin X.dim) ℚ)
  comp f g := f * g
  id_comp f := Matrix.one_mul f
  comp_id f := Matrix.mul_one f
  assoc f g h := Matrix.mul_assoc f g h

instance : Preadditive RatMatCat where
  homGroup X Y := inferInstanceAs (AddCommGroup (Matrix (Fin X.dim) (Fin Y.dim) ℚ))
  add_comp _ _ _ f f' g := Matrix.add_mul f f' g
  comp_add _ _ _ f g g' := Matrix.mul_add f g g'

instance : TwoInvertedCategory RatMatCat where
  half f := fun i j => (1 / 2 : ℚ) * f i j
  two_mul_half f := by
    funext i j
    change (1 / 2 : ℚ) * f i j + (1 / 2 : ℚ) * f i j = f i j
    ring
  half_two_mul f := by
    funext i j
    change (1 / 2 : ℚ) * (f i j + f i j) = f i j
    ring
  half_comp f g := by
    funext i j
    change ∑ k, ((1 / 2 : ℚ) * f i k) * g k j = (1 / 2 : ℚ) * ∑ k, f i k * g k j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  comp_half f g := by
    funext i j
    change ∑ k, f i k * ((1 / 2 : ℚ) * g k j) = (1 / 2 : ℚ) * ∑ k, f i k * g k j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- Object `0` in `RatMatCat` is a zero spectrum (`𝟙 0 = 0`). -/
lemma ratMat_zero_isZero : IsZeroSpectrum (⟨0⟩ : RatMatCat) := by
  unfold IsZeroSpectrum
  funext i j
  exact Fin.elim0 i

/-- First-coordinate inclusion `ℚ ↪ ℚ × ℚ` as a `1 × 2` matrix `[1, 0]`. -/
def ratIncl : (⟨1⟩ : RatMatCat) ⟶ (⟨2⟩ : RatMatCat) :=
  fun _ j => if j = 0 then 1 else 0

/-- First-coordinate projection `ℚ × ℚ ↠ ℚ` as a `2 × 1` matrix `[1; 0]`. -/
def ratProj1 : (⟨2⟩ : RatMatCat) ⟶ (⟨1⟩ : RatMatCat) :=
  fun i _ => if i = 0 then 1 else 0

/-- Second-coordinate projection `ℚ × ℚ ↠ ℚ` as a `2 × 1` matrix `[0; 1]`. -/
def ratProj2 : (⟨2⟩ : RatMatCat) ⟶ (⟨1⟩ : RatMatCat) :=
  fun i _ => if i = 1 then 1 else 0

lemma ratIncl_comp_proj1 : ratIncl ≫ ratProj1 = 𝟙 (⟨1⟩ : RatMatCat) := by
  funext i j
  fin_cases i
  fin_cases j
  change ∑ k : Fin 2, ratIncl 0 k * ratProj1 k 0 = 1
  simp [ratIncl, ratProj1]

lemma ratIncl_comp_proj2 : ratIncl ≫ ratProj2 = (0 : (⟨1⟩ : RatMatCat) ⟶ (⟨1⟩ : RatMatCat)) := by
  funext i j
  fin_cases i
  fin_cases j
  change ∑ k : Fin 2, ratIncl 0 k * ratProj2 k 0 = 0
  simp [ratIncl, ratProj2]

lemma ratProj2_ne_zero : ratProj2 ≠ (0 : (⟨2⟩ : RatMatCat) ⟶ (⟨1⟩ : RatMatCat)) := by
  intro h
  have h10 : (ratProj2 : Matrix (Fin 2) (Fin 1) ℚ) 1 0 = (0 : Matrix (Fin 2) (Fin 1) ℚ) 1 0 :=
    congrFun (congrFun h 1) 0
  simp [ratProj2] at h10

/-- `ratIncl : ⟨1⟩ ⟶ ⟨2⟩` is NOT an epimorphism in `RatMatCat`. -/
lemma ratIncl_not_epi : ¬ Epi ratIncl := by
  intro h
  have heq : ratProj2 = (0 : (⟨2⟩ : RatMatCat) ⟶ (⟨1⟩ : RatMatCat)) := by
    apply h.left_cancellation
    rw [ratIncl_comp_proj2, Limits.comp_zero]
  exact ratProj2_ne_zero heq

/-! ### Compiled non-vacuity witnesses for every input structure -/

/-- Non-vacuity of `BanachLTheoryInput`. -/
abbrev witnessBanach : BanachLTheoryInput RatMatCat where
  BanachAlg := Unit
  L := fun _ => ⟨0⟩
  Loop := fun X => X
  Scalar := ()
  Unitize := fun _ => ()
  HomotopyEquiv := fun _ _ => True
  ExactSeq := fun _ _ _ => True
  CornerIncl := fun _ _ => True
  DenseDirectedUnion := fun _ _ _ => True
  C0Sum := fun _ _ _ => True
  Cone := fun _ => ()
  Susp := fun _ => ()
  FiberSeq := fun X _ Z => Nonempty (X ≅ Z)
  IsColim := fun _ _ _ => True
  IsCoprod := fun _ _ _ => True
  lns_homotopy_inv := fun _ => ⟨Iso.refl _⟩
  excisionDefect := fun _ => ⟨0⟩
  excision_defect_two_killed := fun _ => by
    rw [ratMat_zero_isZero, add_zero]
  excision_of_zero_defect := fun _ _ => ⟨Iso.refl _⟩
  aug_exact := fun _ => trivial
  ampUnit := fun _ => ()
  ampScalar := fun _ => ()
  amp_aug_exact := fun _ => trivial
  cornerMap := fun _ => 𝟙 (⟨0⟩ : RatMatCat)
  cornerUnitMap := fun _ => 𝟙 (⟨0⟩ : RatMatCat)
  cornerScalarMap := fun _ => 𝟙 (⟨0⟩ : RatMatCat)
  unital_morita_middle := fun _ => inferInstance
  unital_morita_scalar := fun _ => inferInstance
  corner_fiber_isIso := fun _ _ _ _ _ => inferInstance
  dense_union_colim := fun _ => trivial
  c0sum_as_dense_union := fun _ => ⟨Unit, fun _ => (), trivial, fun _ => trivial⟩
  cone_exact := fun _ => trivial
  cone_contractible := fun _ => ratMat_zero_isZero
  fiber_of_zero_middle := fun h _ => h

/-- Non-vacuity of `KKExtensionInput`. -/
abbrev witnessKK : KKExtensionInput RatMatCat where
  banach := witnessBanach
  SepGCStar := Unit
  crossed := fun _ => ()
  suspCoeff := fun _ => ()
  coneCoeff := fun _ => ()
  ExtendsToAdditiveKKG := fun _ => True
  ExactOnMappingCones := fun _ => True
  ExtendsToHomologicalKKG := fun _ => True
  PreservesSplitExact := fun _ => True
  PreservesHomotopy := fun _ => True
  PreservesStability := fun _ => True
  PreservesCountableSums := fun _ => True
  meyer_thm_6_6_additive := fun _ _ _ _ _ => trivial
  crossed_mapping_cone_exact := fun _ => trivial
  homological_of_additive_and_cones := fun _ _ _ => trivial
  crossed_split_exact := fun _ => trivial
  crossed_homotopy := fun _ => trivial
  crossed_stability := fun _ _ => trivial
  crossed_countable_sums := fun _ => trivial
  evalSuspMap := fun _ => 𝟙 (⟨0⟩ : RatMatCat)
  coeff_cone_exact := fun _ => trivial
  coeff_cone_zero := fun _ => ratMat_zero_isZero
  eval_susp_isIso_of_cones := fun _ _ _ _ _ => inferInstance

/-- Non-vacuity of `VanishingTransferInput`. -/
abbrev witnessVanishing : VanishingTransferInput where
  G := Unit
  FinSubgroup := Unit
  SepAlg := Unit
  L_fin := fun _ _ => True
  L_deg := fun _ _ => PUnit
  instAddGroupDeg := fun _ _ => inferInstance
  degZero := fun _ =>
    { IntegralForm := Unit
      L0_B_int := PUnit
      L0_B_loc := PUnit
      formClass := fun _ => PUnit.unit
      iotaEps_int := AddMonoidHom.id PUnit
      iotaEps_loc := AddMonoidHom.id PUnit
      toLoc := AddMonoidHom.id PUnit
      toLoc_comm_iotaEps := fun _ => rfl
      no_two_torsion_loc := fun _ _ => rfl
      gu_transfer := fun _ =>
        { Pw := PUnit.unit
          E0 := PUnit.unit
          gu_v2_thm_1_4_identity := rfl
          E0_scalar := rfl }
      clutchData := fun _ =>
        { L0_SigmaB := PUnit
          L0_D := PUnit
          iotaEps_SigmaB := AddMonoidHom.id PUnit
          iotaEps_D := AddMonoidHom.id PUnit
          bottMul := AddMonoidHom.id PUnit
          bottMul_injective := Function.injective_id
          bottMul_comm_iotaEps := fun _ => rfl
          clutchClass := PUnit.unit
          rhoExtend := AddMonoidHom.id PUnit
          rhoExtend_comm_iotaEps := fun _ => rfl
          integral_clutching_identity := rfl
          finite_stab_vanishing := fun _ _ => rfl }
      forms_span_over_Z_half := fun _ hq _ _ => hq ()
      L0_I_embeds := AddMonoidHom.id PUnit
      L0_I_embeds_inj := Function.injective_id
      L0_I_in_ker := fun _ => rfl }
  suspPow := fun _ _ => ()
  susp_preserves_fin_vanishing := fun _ _ _ _ => trivial
  susp_deg_equiv := fun _ _ => AddEquiv.refl PUnit
  four_periodic := fun _ _ => AddEquiv.refl PUnit

/-- Non-vacuity of `InductionInput`. -/
abbrev witnessInduction : InductionInput RatMatCat where
  src_H := ⟨1⟩
  tgt_H := ⟨1⟩
  src_G := ⟨1⟩
  tgt_G := ⟨1⟩
  asmb_H := 𝟙 (⟨1⟩ : RatMatCat)
  asmb_G := 𝟙 (⟨1⟩ : RatMatCat)
  comp_src := 𝟙 (⟨1⟩ : RatMatCat)
  comp_tgt := 𝟙 (⟨1⟩ : RatMatCat)
  comm := by simp
  asmb_H_iso := inferInstance
  comp_src_iso := inferInstance
  comp_tgt_iso := inferInstance

/-- Non-vacuity of `CountableAssemblyInput`. -/
abbrev witnessCountable : CountableAssemblyInput RatMatCat where
  SepGCStar := Unit
  src := fun _ => ⟨1⟩
  tgt := fun _ => ⟨1⟩
  asmb := fun _ => 𝟙 (⟨1⟩ : RatMatCat)
  cofib := fun _ => ⟨0⟩
  isIso_of_zero_cofib := fun _ _ => inferInstance
  zero_cofib_of_isIso := fun _ _ => ratMat_zero_isZero
  projPart := fun _ => ()
  nullPart := fun _ => ()
  cofib_exact_triangle := fun _ _ _ => ratMat_zero_isZero
  IndGen := fun _ => Unit
  ind_witness := fun _ _ => witnessInduction
  localizing_from_all_inductions := fun _ _ => ratMat_zero_isZero
  FGSubgroup := Unit
  vanish_witness := fun _ => witnessVanishing
  restricted_null := fun _ _ => ()
  vanish_finite_hyp := fun _ _ _ => trivial
  null_zero_of_all_fg_vanishing := fun _ _ => ratMat_zero_isZero

/-- Non-vacuity of `CompletedAssemblySystem` with nontrivial objects `⟨1⟩` (`ℚ`). -/
abbrev witnessCompleted : CompletedAssemblySystem RatMatCat where
  ComplexGCStar := fun _ _ => Unit
  RealGCStar := fun _ _ => Unit
  srcComplex := fun _ _ _ => ⟨1⟩
  tgtComplex := fun _ _ _ => ⟨1⟩
  asmComplex := fun _ _ _ => 𝟙 (⟨1⟩ : RatMatCat)
  srcReal := fun _ _ _ => ⟨1⟩
  tgtReal := fun _ _ _ => ⟨1⟩
  asmReal := fun _ _ _ => 𝟙 (⟨1⟩ : RatMatCat)
  StageIdx := fun _ _ _ => Unit
  stageNonempty := fun _ _ _ => ⟨()⟩
  stageInput := fun _ _ _ _ => witnessCountable
  stageAlg := fun _ _ _ _ => ()
  IsFilteredColimObj := fun _ _ _ => True
  source_colim := fun _ _ _ => trivial
  target_colim := fun _ _ _ => trivial
  isIso_of_stage_isIso := fun _ _ _ _ _ _ _ => inferInstance
  complexifyAlg := fun _ _ _ => ()
  c_src := fun _ _ _ => 𝟙 (⟨1⟩ : RatMatCat)
  c_tgt := fun _ _ _ => 𝟙 (⟨1⟩ : RatMatCat)
  r_src := fun _ _ _ => 𝟙 (⟨1⟩ : RatMatCat) + 𝟙 (⟨1⟩ : RatMatCat)
  r_tgt := fun _ _ _ => 𝟙 (⟨1⟩ : RatMatCat) + 𝟙 (⟨1⟩ : RatMatCat)
  c_natural := fun _ _ _ => by simp
  r_natural := fun _ _ _ => by simp
  rc_src_double := fun _ _ _ => by simp
  rc_tgt_double := fun _ _ _ => by simp

/-- Nontrivial non-vacuity witness for `FJAssemblySystem`: `D_VC = ⟨1⟩`, `L_alg = ⟨2⟩`,
`L_comp = ⟨1⟩`, `alpha = ratIncl` (proper split summand, NOT epic!), `j = ratProj1`. -/
abbrev witnessFJ : FJAssemblySystem RatMatCat where
  completed := witnessCompleted
  trivReal := fun _ _ => ()
  trivComplex := fun _ _ => ()
  D_VC := fun _ _ _ => ⟨1⟩
  D_Fin := fun _ _ _ => ⟨1⟩
  L_alg := fun _ _ _ => ⟨2⟩
  alpha := fun _ _ _ => ratIncl
  u := fun _ _ _ => 𝟙 (⟨1⟩ : RatMatCat)
  u_isIso := fun _ _ _ => inferInstance
  v := fun _ _ R => match R with
    | .int => 𝟙 (⟨1⟩ : RatMatCat)
    | .real => 𝟙 (⟨1⟩ : RatMatCat)
    | .complex => 𝟙 (⟨1⟩ : RatMatCat)
  v_isIso := fun _ _ R => by
    cases R <;> exact ⟨⟨𝟙 (⟨1⟩ : RatMatCat), Category.id_comp _, Category.id_comp _⟩⟩
  j := fun _ _ R => match R with
    | .int => ratProj1
    | .real => ratProj1
    | .complex => ratProj1
  diagram_comm := fun _ _ R => by
    cases R <;> (
      dsimp only [CompletedAssemblySystem.trivAsm, CompletedAssemblySystem.trivTgt,
        CompletedAssemblySystem.trivSrc, witnessCompleted, CoeffRing.completionField]
      rw [Category.id_comp, Category.id_comp, ratIncl_comp_proj1])
  BG_L_Z := fun _ _ => ⟨1⟩
  tf_equiv := fun _ _ _ => 𝟙 (⟨1⟩ : RatMatCat)
  tf_equiv_isIso := fun _ _ _ => inferInstance

/-- Witness confirming `FJAssemblySystem` is non-vacuous and does NOT force `alpha` to be epic. -/
theorem nonvac_fj_non_epi :
    ∃ S : FJAssemblySystem RatMatCat, ¬ Epi (S.alpha Unit .int) :=
  ⟨witnessFJ, ratIncl_not_epi⟩

/-- Nontrivial non-vacuity witness for `NormalInvariantInput` with a nonzero `2`-torsion class
`t_f = 1 ∈ ZMod 2` whose assembly vanishes (`per_asmb = 0`, which is injective after inverting `2`
because `(ZMod 2)[1/2] = 0`). -/
abbrev witnessNormal : NormalInvariantInput RatMatCat where
  fj := witnessFJ
  dim := 5
  dim_ge_five := le_refl 5
  π := Unit
  pi_torsion_free := fun g _ _ _ => Subsingleton.elim g 1
  H_n_conn := ZMod 2
  H_n_per := ZMod 2
  H_n_Bpi := ZMod 2
  L_n_Zpi := PUnit
  t_f := (1 : ZMod 2)
  conn_map := AddMonoidHom.id (ZMod 2)
  conn_map_inj := Function.injective_id
  asph_equiv := AddEquiv.refl (ZMod 2)
  per_asmb := 0
  asmb_vanishes := rfl
  loc_asmb_inj_of_split := fun _ x y _ => by
    have hz : ∀ z : LocalizedModule (Submonoid.powers (2 : ℤ)) (ZMod 2), z = 0 := by
      intro z
      refine LocalizedModule.induction_on (fun a s => ?_) z
      rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
      refine ⟨⟨2, ⟨1, pow_one 2⟩⟩, ?_⟩
      change (2 : ℤ) • (s.1 • a) = (2 : ℤ) • (s.1 • (0 : ZMod 2))
      rw [smul_zero, smul_zero, ← mul_smul, mul_comm, mul_smul]
      have h2 : (2 : ℤ) • a = 0 := by
        fin_cases a <;> decide
      rw [h2, smul_zero]
    rw [hz x, hz y]

/-- Witness confirming `NormalInvariantInput` is satisfiable with a genuinely nonzero `2`-torsion
normal invariant `t_f ≠ 0` satisfying `2 • t_f = 0`. -/
theorem nonvac_normal_order_two :
    ∃ I : NormalInvariantInput RatMatCat, I.t_f ≠ 0 ∧ (2 : ℤ) • I.t_f = 0 :=
  ⟨witnessNormal, by decide, by decide⟩

end FarrellJonesAwayFrom2
