-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FarrellJonesAwayFrom2.Defs.AlgebraicCore
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Set.Countable
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

namespace FarrellJonesAwayFrom2

/-! ### Section 4.2: Corner-inclusion unitization homomorphism -/

/-- Section 4.2 (Corner-inclusion unitization): For a multiplicative `*`-preserving map `f : R → S`
whose image of `1` is a self-adjoint idempotent `e = f 1` acting as a two-sided unit on `im f`,
`(x, t) ↦ (f x + t(1 - e), t)` preserves `1`, `+`, `*`, `*`-involution, and augmentation. -/
theorem corner_unitization_hom_proof {F R S : Type*} [CommRing F] [StarRing F]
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
    (∀ p : R × F, (cornerUnitMap f p).2 = p.2) := by
  have he_idem : f 1 * f 1 = f 1 := by
    rw [← hf_mul, mul_one]
  have he_star : star (f 1) = f 1 := by
    rw [← hf_star, star_one]
  have h1e_idem : (1 - f 1) * (1 - f 1) = 1 - f 1 := by
    rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, mul_one, he_idem]
    abel
  have hfx_1e : ∀ x, f x * (1 - f 1) = 0 := fun x => by
    rw [mul_sub, mul_one, hf_right, sub_self]
  have h1e_fx : ∀ x, (1 - f 1) * f x = 0 := fun x => by
    rw [sub_mul, one_mul, hf_left, sub_self]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold cornerUnitMap
    ext
    · simp only [map_one, one_mul, add_sub_cancel]
    · rfl
  · intro p q
    unfold cornerUnitMap
    ext
    · simp only [Prod.fst_add, Prod.snd_add, hf_add, map_add, add_mul]
      abel
    · rfl
  · intro p q
    unfold cornerUnitMap
    ext
    · simp only [Prod.fst_mul, Prod.snd_mul, hf_mul, map_mul]
      have hcross1 : f p.1 * (algebraMap F S q.2 * (1 - f 1)) = 0 := by
        rw [← mul_assoc, ← Algebra.commutes q.2 (f p.1), mul_assoc, hfx_1e, mul_zero]
      have hcross2 : algebraMap F S p.2 * (1 - f 1) * f q.1 = 0 := by
        rw [mul_assoc, h1e_fx, mul_zero]
      have hdiag :
          algebraMap F S p.2 * (1 - f 1) * (algebraMap F S q.2 * (1 - f 1)) =
            algebraMap F S p.2 * algebraMap F S q.2 * (1 - f 1) := by
        calc
          algebraMap F S p.2 * (1 - f 1) * (algebraMap F S q.2 * (1 - f 1))
              = algebraMap F S p.2 * ((1 - f 1) * algebraMap F S q.2) * (1 - f 1) := by
                simp only [mul_assoc]
          _ = algebraMap F S p.2 * (algebraMap F S q.2 * (1 - f 1)) * (1 - f 1) := by
                rw [← Algebra.commutes q.2 (1 - f 1)]
          _ = algebraMap F S p.2 * algebraMap F S q.2 * ((1 - f 1) * (1 - f 1)) := by
                simp only [mul_assoc]
          _ = algebraMap F S p.2 * algebraMap F S q.2 * (1 - f 1) := by
                rw [h1e_idem]
      rw [add_mul, mul_add, mul_add, hcross1, hcross2, hdiag, add_zero, zero_add]
    · rfl
  · intro p
    unfold cornerUnitMap
    ext
    · simp only [Prod.fst_star, Prod.snd_star, star_add, star_mul, star_sub, star_one,
        hf_star, he_star, h_alg_star]
      rw [Algebra.commutes (star p.2) (1 - f 1)]
    · rfl
  · intro p
    rfl

/-! ### Section 4.2: Coset cofinal enlargement and stabilizer identification -/

/-- Section 4.2 (Coset cofinal enlargement and stabilizer identification): Any finite subset
`P ⊆ S × (G ⧸ H)` embeds in a finite `P' ⊇ P` meeting every `G`-orbit component at a base
index `(s₀, H)`, and `g ∈ cosetBaseStab H s₀ ↔ g ∈ H ∧ g • s₀ = s₀`. -/
theorem coset_cofinal_enlargement_and_stab_proof {G S : Type*} [Group G] [MulAction G S]
    (H : Subgroup G) [DecidableEq S] [DecidableEq (G ⧸ H)]
    (P : Finset (S × (G ⧸ H))) :
    (∃ P' : Finset (S × (G ⧸ H)), P ⊆ P' ∧
      ∀ p ∈ P', ∃ (g : G) (s₀ : S),
        (s₀, (QuotientGroup.mk 1 : G ⧸ H)) ∈ P' ∧
        diagCosetAct H g (s₀, (QuotientGroup.mk 1 : G ⧸ H)) = p) ∧
    (∀ (s₀ : S) (g : G), g ∈ cosetBaseStab H s₀ ↔ g ∈ H ∧ g • s₀ = s₀) := by
  refine ⟨?_, ?_⟩
  · let baseOf : S × (G ⧸ H) → S × (G ⧸ H) :=
      fun p => ((Quotient.out p.2)⁻¹ • p.1, (QuotientGroup.mk 1 : G ⧸ H))
    refine ⟨P ∪ P.image baseOf, Finset.subset_union_left, ?_⟩
    intro p hp
    rcases Finset.mem_union.mp hp with hpP | hpBase
    · refine ⟨Quotient.out p.2, (Quotient.out p.2)⁻¹ • p.1, ?_, ?_⟩
      · exact Finset.mem_union_right P (Finset.mem_image.mpr ⟨p, hpP, rfl⟩)
      · unfold diagCosetAct
        apply Prod.ext
        · exact smul_inv_smul (Quotient.out p.2) p.1
        · change (QuotientGroup.mk ((Quotient.out p.2) * 1) : G ⧸ H) = p.2
          rw [mul_one]
          exact Quotient.out_eq p.2
    · rcases Finset.mem_image.mp hpBase with ⟨q, hqP, rfl⟩
      refine ⟨1, (Quotient.out q.2)⁻¹ • q.1, ?_, ?_⟩
      · exact Finset.mem_union_right P (Finset.mem_image.mpr ⟨q, hqP, rfl⟩)
      · unfold diagCosetAct
        simp [baseOf]
  · intro s₀ g
    change (g • s₀, (QuotientGroup.mk (g * 1) : G ⧸ H)) = (s₀, (QuotientGroup.mk 1 : G ⧸ H)) ↔
      g ∈ H ∧ g • s₀ = s₀
    rw [Prod.mk.injEq, and_comm, mul_one, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff]

/-! ### Section 5.1: Directedness of countable subgroups -/

/-- Section 5.1 (Directedness of countable subgroups): Every countable subset of a group `G`
generates a countable subgroup, and any two countable subgroups lie in a common countable
subgroup. -/
theorem countable_subgroups_directed_proof {G : Type*} [Group G] :
    (∀ S : Set G, S.Countable → (Subgroup.closure S : Set G).Countable) ∧
    (∀ K₁ K₂ : Subgroup G, (K₁ : Set G).Countable → (K₂ : Set G).Countable →
      ∃ K : Subgroup G, K₁ ≤ K ∧ K₂ ≤ K ∧ (K : Set G).Countable) := by
  have hclosure : ∀ S : Set G, S.Countable → (Subgroup.closure S : Set G).Countable := by
    intro S hS
    let T : Set G := S ∪ (fun x : G => x⁻¹) '' S
    have hT : T.Countable := hS.union (hS.image _)
    have : Countable T := hT.to_subtype
    let eval : List T → G := fun l => (l.map Subtype.val).prod
    let invElem : T → T := fun t =>
      ⟨t.1⁻¹, by
        rcases t.2 with ht | ⟨s, hs, hst⟩
        · exact Or.inr ⟨t.1, ht, rfl⟩
        · have hts : t.1⁻¹ = s := by
            rw [← hst, inv_inv]
          exact Or.inl (hts ▸ hs)⟩
    have heval_inv : ∀ l : List T, eval (l.map invElem).reverse = (eval l)⁻¹ := by
      intro l
      induction l with
      | nil => simp [eval]
      | cons t ts ih =>
        simp only [eval, List.map_cons, List.reverse_cons, List.map_append, List.prod_append,
          List.prod_cons, mul_inv_rev]
        change eval (ts.map invElem).reverse * (t.1⁻¹ * 1) = (eval ts)⁻¹ * t.1⁻¹
        rw [ih, mul_one]
    have hsub : (Subgroup.closure S : Set G) ⊆ Set.range eval := by
      intro x hx
      refine Subgroup.closure_induction (p := fun y _ => y ∈ Set.range eval) ?_ ?_ ?_ ?_ hx
      · intro s hs
        exact ⟨[⟨s, Or.inl hs⟩], by simp [eval]⟩
      · exact ⟨[], by simp [eval]⟩
      · intro a b _ _ ha hb
        rcases ha with ⟨la, rfl⟩
        rcases hb with ⟨lb, rfl⟩
        exact ⟨la ++ lb, by simp [eval]⟩
      · intro a _ ha
        rcases ha with ⟨la, rfl⟩
        exact ⟨(la.map invElem).reverse, heval_inv la⟩
    exact (Set.countable_range eval).mono hsub
  refine ⟨hclosure, ?_⟩
  intro K₁ K₂ hK₁ hK₂
  refine ⟨Subgroup.closure ((K₁ : Set G) ∪ (K₂ : Set G)), ?_, ?_, hclosure _ (hK₁.union hK₂)⟩
  · intro x hx
    exact Subgroup.subset_closure (Or.inl hx)
  · intro x hx
    exact Subgroup.subset_closure (Or.inr hx)

end FarrellJonesAwayFrom2
