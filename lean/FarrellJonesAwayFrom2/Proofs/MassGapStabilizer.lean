-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FarrellJonesAwayFrom2.Defs.AlgebraicCore
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace FarrellJonesAwayFrom2

open scoped BigOperators

/-! ### Section 3.2: Mass-gap telescoping, pigeonhole, and strict-gap atom matching -/

private lemma mass_gap_sum_general (z : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, massGap z j =
      (∑ j ∈ Finset.range m, z j) - (m : ℝ) * z m := by
  induction m with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    unfold massGap
    push_cast
    ring

/-- Section 3.2 (Mass-gap telescoping): For `z : ℕ → ℝ` padded with `z m = 0`,
the mass gaps `Δ_{j+1}(z) = (j + 1)(z(j) - z(j + 1))` sum to `∑_{j < m} z(j)`. -/
theorem mass_gap_sum_eq_total_proof (z : ℕ → ℝ) (m : ℕ) (hpad : z m = 0) :
    ∑ j ∈ Finset.range m, massGap z j = ∑ j ∈ Finset.range m, z j := by
  rw [mass_gap_sum_general, hpad, mul_zero, sub_zero]

/-- Section 3.2 (Mass-gap pigeonhole): If `m > 0`, `z m = 0`, and `∑_{j < m} z(j) = 1`,
then some rank `j < m` has gap `Δ_{j+1}(z) ≥ 1 / m = 20 δ` (where `δ = 1 / (20 m)`). -/
theorem mass_gap_pigeonhole_proof (z : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (hpad : z m = 0)
    (hsum : ∑ j ∈ Finset.range m, z j = 1) :
    ∃ j < m, (1 : ℝ) / (m : ℝ) ≤ massGap z j := by
  by_contra h
  push Not at h
  have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hm)
  have hlt : ∑ j ∈ Finset.range m, massGap z j < ∑ _j ∈ Finset.range m, ((1 : ℝ) / (m : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hne (fun j hj => h j (Finset.mem_range.mp hj))
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hrhs : ∑ _j ∈ Finset.range m, ((1 : ℝ) / (m : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel hm_ne]
  rw [mass_gap_sum_eq_total_proof z m hpad, hsum, hrhs] at hlt
  exact lt_irrefl (1 : ℝ) hlt

/-- Section 3.2 (Strict-gap atom matching): If `S, S' : Finset G` have the same size, `S` has
strict gap `> d` in `z`, `S'` is a top-mass set in `z'`, and `∀ x ≠ y`,
`|z x - z'(g⁻¹ x)| + |z y - z'(g⁻¹ y)| ≤ d`, then `S = g • S'`. -/
theorem strict_gap_atom_matching_proof {G : Type*} [Group G] [DecidableEq G]
    (z z' : G → ℝ) (g : G) (S S' : Finset G) (d : ℝ)
    (hcard : S.card = S'.card)
    (hgap : ∀ x ∈ S, ∀ y, y ∉ S → d < z x - z y)
    (htop : ∀ x ∈ S', ∀ y, y ∉ S' → z' y ≤ z' x)
    (hdist : ∀ x y : G, x ≠ y →
      |z x - z' (g⁻¹ * x)| + |z y - z' (g⁻¹ * y)| ≤ d) :
    S = S'.image (g * ·) := by
  set T : Finset G := S'.image (g * ·)
  have hTcard : T.card = S.card := by
    rw [Finset.card_image_of_injective S' (mul_right_injective g), hcard]
  by_contra hne
  have hnot_sub_ST : ¬ S ⊆ T := fun hsub =>
    hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hTcard))
  have hnot_sub_TS : ¬ T ⊆ S := fun hsub =>
    hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hTcard.symm)).symm
  obtain ⟨x, hxS, hxT⟩ := Finset.not_subset.mp hnot_sub_ST
  obtain ⟨y, hyT, hyS⟩ := Finset.not_subset.mp hnot_sub_TS
  have hxy : x ≠ y := fun heq => hyS (heq ▸ hxS)
  have hyS' : g⁻¹ * y ∈ S' := by
    rcases Finset.mem_image.mp hyT with ⟨u, huS', rfl⟩
    simpa [inv_mul_cancel_left] using huS'
  have hxS' : g⁻¹ * x ∉ S' := by
    intro hmem
    apply hxT
    exact Finset.mem_image.mpr ⟨g⁻¹ * x, hmem, mul_inv_cancel_left g x⟩
  have hgap_xy : d < z x - z y := hgap x hxS y hyS
  have htop_xy : z' (g⁻¹ * x) ≤ z' (g⁻¹ * y) := htop (g⁻¹ * y) hyS' (g⁻¹ * x) hxS'
  have hdist_xy : |z x - z' (g⁻¹ * x)| + |z y - z' (g⁻¹ * y)| ≤ d := hdist x y hxy
  have h1 : z x - z' (g⁻¹ * x) ≤ |z x - z' (g⁻¹ * x)| := le_abs_self _
  have h2 : z' (g⁻¹ * y) - z y ≤ |z y - z' (g⁻¹ * y)| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

/-! ### Section 3.3: Finite stabilizers of finite subsets -/

/-- Section 3.3 (Finite stabilizers): For every discrete group `G` and every nonempty finite
subset `S ⊆ G`, the left-translation stabilizer `leftStab S` is finite of cardinality `≤ |S|`. -/
theorem finite_subset_stabilizer_finite_proof {G : Type*} [Group G] (S : Finset G)
    (hS : S.Nonempty) :
    Finite (leftStab S) ∧ Nat.card (leftStab S) ≤ S.card := by
  obtain ⟨s₀, hs₀⟩ := hS
  let φ : leftStab S → S := fun g => ⟨g.1 * s₀, (g.2 s₀).mp hs₀⟩
  have hφ : Function.Injective φ := by
    intro g₁ g₂ h
    apply Subtype.ext
    have hval : g₁.1 * s₀ = g₂.1 * s₀ := congrArg Subtype.val h
    exact mul_right_cancel hval
  have : Finite (leftStab S) := Finite.of_injective φ hφ
  refine ⟨this, ?_⟩
  have hle : Nat.card (leftStab S) ≤ Nat.card S := Nat.card_le_card_of_injective φ hφ
  simpa only [Nat.card_coe_set_eq, Finset.coe_sort_coe, Nat.card_eq_fintype_card,
    Fintype.card_coe] using hle

/-- Section 3.3 (Finite tuple stabilizers): For every discrete group `G` and every indexed tuple
`T : ι → Finset G` containing at least one nonempty finite subset `T i₀`, the joint stabilizer
`tupleStab T` is finite with `Nat.card (tupleStab T) ≤ (T i₀).card`. -/
theorem finite_tuple_stabilizer_finite_proof {G : Type*} [Group G] {ι : Type*}
    (T : ι → Finset G) (i₀ : ι) (hT : (T i₀).Nonempty) :
    Finite (tupleStab T) ∧ Nat.card (tupleStab T) ≤ (T i₀).card := by
  have hsub := finite_subset_stabilizer_finite_proof (T i₀) hT
  have : Finite (leftStab (T i₀)) := hsub.1
  have hle : tupleStab T ≤ leftStab (T i₀) := iInf_le (fun i => leftStab (T i)) i₀
  let incl : tupleStab T → leftStab (T i₀) := fun g => ⟨g.1, hle g.2⟩
  have hinj : Function.Injective incl := fun _ _ h =>
    Subtype.ext (congrArg (Subtype.val : leftStab (T i₀) → G) h)
  exact ⟨Finite.of_injective incl hinj,
    (Nat.card_le_card_of_injective incl hinj).trans hsub.2⟩

end FarrellJonesAwayFrom2
