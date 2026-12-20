-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FarrellJonesAwayFrom2.Defs.SpectraAndAssembly
import FarrellJonesAwayFrom2.Proofs.Realification
import FarrellJonesAwayFrom2.Proofs.VanishingAndAssembly

@[expose] public section

namespace FarrellJonesAwayFrom2

open CategoryTheory

/-- Theorem 1.2(a): proof of completed assembly equivalence for arbitrary discrete `G` and
arbitrary complex `G`-`C^*`-algebra `A`. -/
theorem completed_assembly_complex_proof {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (S : CompletedAssemblySystem 𝒞)
    (G : Type) [Group G] (A : S.ComplexGCStar G) :
    IsIso (S.asmComplex G A) :=
  S.isIso_of_stage_isIso G A
    (S.stageNonempty G A)
    (S.source_colim G A)
    (S.target_colim G A)
    fun i => countable_separable_assembly_equiv_proof (S.stageInput G A i) (S.stageAlg G A i)

/-- Theorem 1.2(b): proof of completed assembly equivalence for arbitrary discrete `G` and
arbitrary real `G`-`C^*`-algebra `A` via diagram realification `(1/2) r_s asmb_ℂ^{-1} c_t`. -/
theorem completed_assembly_real_proof {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (S : CompletedAssemblySystem 𝒞)
    (G : Type) [Group G] (A : S.RealGCStar G) :
    IsIso (S.asmReal G A) := by
  have : IsIso (S.asmComplex G (S.complexifyAlg G A)) :=
    completed_assembly_complex_proof S G (S.complexifyAlg G A)
  have hinv := realification_two_sided_inverse_proof
    (S.asmReal G A) (S.asmComplex G (S.complexifyAlg G A))
    (S.c_src G A) (S.c_tgt G A) (S.r_src G A) (S.r_tgt G A)
    (S.c_natural G A) (S.r_natural G A)
    (S.rc_src_double G A) (S.rc_tgt_double G A)
  exact ⟨⟨TwoInvertedCategory.half
      (S.c_tgt G A ≫ inv (S.asmComplex G (S.complexifyAlg G A)) ≫ S.r_src G A),
    hinv.1, hinv.2⟩⟩

/-- Theorem 1.1(a): proof that the composite `α_{G, R} ≫ j` into the completed target
`L(ℓ^1(G, F))` is an equivalence of spectra away from 2. -/
theorem fj_composite_equiv_proof {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (S : FJAssemblySystem 𝒞)
    (G : Type) [Group G] (R : CoeffRing) :
    IsIso (S.alpha G R ≫ S.j G R) := by
  have : IsIso (S.u G R) := S.u_isIso G R
  have : IsIso (S.v G R) := S.v_isIso G R
  have : IsIso (S.completed.trivAsm G (S.trivReal G) (S.trivComplex G) R.completionField) := by
    cases hF : R.completionField
    · exact completed_assembly_real_proof S.completed G (S.trivReal G)
    · exact completed_assembly_complex_proof S.completed G (S.trivComplex G)
  have heq : S.alpha G R ≫ S.j G R =
      inv (S.u G R) ≫ S.v G R ≫
        S.completed.trivAsm G (S.trivReal G) (S.trivComplex G) R.completionField := by
    rw [IsIso.eq_inv_comp, S.diagram_comm G R]
  rw [heq]
  infer_instance

/-- Theorem 1.1(b): proof that `α_{G, R}` into the algebraic target `L^{q,⟨-∞⟩}(RG)` is split
injective as a map of spectra away from 2. -/
theorem fj_split_injective_proof {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (S : FJAssemblySystem 𝒞)
    (G : Type) [Group G] (R : CoeffRing) :
    ∃ r : S.L_alg G R ⟶ S.D_VC G R, S.alpha G R ≫ r = 𝟙 (S.D_VC G R) := by
  have : IsIso (S.alpha G R ≫ S.j G R) := fj_composite_equiv_proof S G R
  refine ⟨S.j G R ≫ inv (S.alpha G R ≫ S.j G R), ?_⟩
  rw [← Category.assoc, IsIso.hom_inv_id]

/-- Theorem 1.1(c): proof of torsion-free integral Novikov split injectivity away from 2. -/
theorem fj_torsion_free_novikov_proof {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (S : FJAssemblySystem 𝒞)
    (G : Type) [Group G]
    (htf : ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) :
    ∃ r : S.L_alg G .int ⟶ S.BG_L_Z G,
      S.novikovMap G htf ≫ r = 𝟙 (S.BG_L_Z G) := by
  rcases fj_split_injective_proof S G .int with ⟨r, hr⟩
  have : IsIso (S.u G .int) := S.u_isIso G .int
  have : IsIso (S.tf_equiv G htf) := S.tf_equiv_isIso G htf
  refine ⟨r ≫ inv (S.u G .int) ≫ inv (S.tf_equiv G htf), ?_⟩
  unfold FJAssemblySystem.novikovMap
  calc
    (S.tf_equiv G htf ≫ S.u G .int ≫ S.alpha G .int) ≫
        (r ≫ inv (S.u G .int) ≫ inv (S.tf_equiv G htf))
        = S.tf_equiv G htf ≫ S.u G .int ≫ (S.alpha G .int ≫ r) ≫
            inv (S.u G .int) ≫ inv (S.tf_equiv G htf) := by
          simp only [Category.assoc]
    _ = S.tf_equiv G htf ≫ (S.u G .int ≫ inv (S.u G .int)) ≫
            inv (S.tf_equiv G htf) := by
          rw [hr]
          simp only [Category.id_comp, Category.assoc]
    _ = S.tf_equiv G htf ≫ inv (S.tf_equiv G htf) := by
          simp only [IsIso.hom_inv_id, Category.id_comp]
    _ = 𝟙 (S.BG_L_Z G) := IsIso.hom_inv_id _

/-- Corollary 1.3: hypothesis-parametrized proof that `t(f)` has `2`-primary order from
Theorem 1.1(c) and the `2`-primary localization kernel characterization. -/
theorem normal_invariant_two_primary_proof {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [TwoInvertedCategory 𝒞] (I : NormalInvariantInput 𝒞)
    (hker : ∀ (x : I.H_n_Bpi),
      LocalizedModule.mk x (1 : Submonoid.powers (2 : ℤ)) = 0 ↔
        ∃ k : ℕ, (2 ^ k : ℤ) • x = 0) :
    ∃ k : ℕ, (2 ^ k : ℤ) • I.t_f = 0 := by
  have hsplit := fj_torsion_free_novikov_proof I.fj I.π I.pi_torsion_free
  have hinj : Function.Injective (locAway2Map I.per_asmb) := I.loc_asmb_inj_of_split hsplit
  have hzero : LocalizedModule.mk (I.asph_equiv (I.conn_map I.t_f))
      (1 : Submonoid.powers (2 : ℤ)) = 0 := by
    apply hinj
    have hlhs : locAway2Map I.per_asmb
        (LocalizedModule.mk (I.asph_equiv (I.conn_map I.t_f))
          (1 : Submonoid.powers (2 : ℤ))) =
        LocalizedModule.mk (I.per_asmb (I.asph_equiv (I.conn_map I.t_f)))
          (1 : Submonoid.powers (2 : ℤ)) := rfl
    have hrhs : locAway2Map I.per_asmb (0 : LocalizedModule (Submonoid.powers (2 : ℤ)) I.H_n_Bpi) =
        LocalizedModule.mk (I.per_asmb 0) (1 : Submonoid.powers (2 : ℤ)) := by
      rw [← LocalizedModule.zero_mk (1 : Submonoid.powers (2 : ℤ))]
      rfl
    rw [hlhs, hrhs, I.asmb_vanishes, map_zero]
  rcases (hker (I.asph_equiv (I.conn_map I.t_f))).mp hzero with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  apply I.conn_map_inj
  apply I.asph_equiv.injective
  calc
    I.asph_equiv (I.conn_map ((2 ^ k : ℤ) • I.t_f))
        = (2 ^ k : ℤ) • I.asph_equiv (I.conn_map I.t_f) := by
          rw [map_zsmul, map_zsmul]
    _ = 0 := hk
    _ = I.asph_equiv (I.conn_map 0) := by rw [map_zero, map_zero]

end FarrellJonesAwayFrom2
