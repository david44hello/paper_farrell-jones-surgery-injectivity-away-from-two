-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FarrellJonesAwayFrom2.Defs.AlgebraicCore
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace FarrellJonesAwayFrom2

/-! ### Section 5.4: Kernel of localization away from 2 -/

/-- Section 5.4 (Kernel of localization away from 2): In any abelian group `A`, an element `x`
maps to `0` in `A[1/2] = LocalizedModule (Submonoid.powers 2) A` if and only if some power of `2`
annihilates `x`. -/
theorem localized_away_two_kernel_iff_proof {A : Type*} [AddCommGroup A] (x : A) :
    LocalizedModule.mk x (1 : Submonoid.powers (2 : ℤ)) = 0 ↔
      ∃ k : ℕ, (2 ^ k : ℤ) • x = 0 := by
  have hzero : (0 : LocalizedModule (Submonoid.powers (2 : ℤ)) A) =
      LocalizedModule.mk 0 (1 : Submonoid.powers (2 : ℤ)) :=
    (LocalizedModule.zero_mk (1 : Submonoid.powers (2 : ℤ))).symm
  rw [hzero, LocalizedModule.mk_eq]
  constructor
  · rintro ⟨⟨u, k, rfl⟩, hu⟩
    refine ⟨k, ?_⟩
    simpa only [Submonoid.smul_def, OneMemClass.coe_one, one_zsmul, smul_zero] using hu
  · rintro ⟨k, hk⟩
    refine ⟨⟨(2 : ℤ) ^ k, k, rfl⟩, ?_⟩
    simpa only [Submonoid.smul_def, OneMemClass.coe_one, one_zsmul, smul_zero] using hk

/-! ### Section 6.1: Odd-prime torsion survives inverting 2, and finite isotropy counterexample -/

/-- Section 6.1 (Odd-prime torsion survives inverting 2): For any odd prime `p`, `2` is a unit
in `ℤ/pℤ` and `ℤ/pℤ` is nontrivial. -/
theorem odd_prime_two_is_unit_zmod_proof (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    IsUnit (2 : ZMod p) ∧ ∃ x : ZMod p, x ≠ 0 := by
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp.two_le
    exact hp2 (le_antisymm hle hge)
  have hbez : ((Nat.gcd 2 p : ℕ) : ℤ) = (2 : ℤ) * Nat.gcdA 2 p + (p : ℤ) * Nat.gcdB 2 p :=
    Nat.gcd_eq_gcd_ab 2 p
  have hbez1 : (1 : ℤ) = (2 : ℤ) * Nat.gcdA 2 p + (p : ℤ) * Nat.gcdB 2 p := by
    simpa only [hcop.gcd_eq_one, Nat.cast_one] using hbez
  have hunit : IsUnit (2 : ZMod p) := by
    rw [isUnit_iff_exists_inv]
    refine ⟨(Nat.gcdA 2 p : ZMod p), ?_⟩
    have hcast : ((1 : ℤ) : ZMod p) =
        (((2 : ℤ) * Nat.gcdA 2 p + (p : ℤ) * Nat.gcdB 2 p : ℤ) : ZMod p) :=
      congrArg (Int.cast : ℤ → ZMod p) hbez1
    simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, add_zero] at hcast
    exact hcast.symm
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  exact ⟨hunit, 1, one_ne_zero⟩

/-- Section 6.1 (Why finite isotropy matters): For an odd prime `p`, if `L_1(ℂ C_p) = 0`
and `H_1(BC_p; L(ℂ))` contains a copy of `ℤ/pℤ`, then no homomorphism
`H_1(BC_p; L(ℂ)) → L_1(ℂ C_p)` is injective. -/
theorem finite_isotropy_counterexample_proof (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {H1 L1 : Type*} [AddCommGroup H1] [AddCommGroup L1]
    (hL1 : ∀ y : L1, y = 0)
    (emb : ZMod p →+ H1) (hemb : Function.Injective emb)
    (f : H1 →+ L1) :
    ¬ Function.Injective f := by
  intro hfinj
  obtain ⟨_, x, hx⟩ := odd_prime_two_is_unit_zmod_proof p hp hp2
  have hemb_ne : emb x ≠ 0 := by
    intro hzero
    exact hx (hemb (hzero.trans (map_zero emb).symm))
  have hf_eq : f (emb x) = f 0 := by
    rw [hL1 (f (emb x)), hL1 (f 0)]
  exact hemb_ne (hfinj hf_eq)

/-! ### Section 6.2: Integral completion non-surjectivity -/

/-- Section 6.2 (Why completion uses `1/2`): An additive `ℤ/2ℤ`-invariant descending to `L_0`
(vanishing on hyperbolic forms `x + x̄` since `2 c_1 ≡ 0 (mod 2)`) that vanishes on the image of
`L_0(ℂ[ℤ^2])` and is nonzero on the Hopf pullback class shows `L_0(ℂ[ℤ^2]) → L_0(ℓ^1(ℤ^2, ℂ))`
is not surjective. -/
theorem integral_completion_not_surjective_proof
    {L0_alg L0_comp : Type*} [AddCommGroup L0_alg] [AddCommGroup L0_comp]
    (comp : L0_alg →+ L0_comp)
    (c1_mod2 : L0_comp →+ ZMod 2)
    (h_alg_zero : ∀ x : L0_alg, c1_mod2 (comp x) = 0)
    (hopf : L0_comp) (h_hopf : c1_mod2 hopf = 1) :
    ¬ Function.Surjective comp ∧
    ∀ n : ℤ, ((n + n : ℤ) : ZMod 2) = 0 := by
  refine ⟨?_, ?_⟩
  · intro hsurj
    obtain ⟨x, hx⟩ := hsurj hopf
    have h0 : c1_mod2 hopf = 0 := hx ▸ h_alg_zero x
    rw [h_hopf] at h0
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) h0
  · intro n
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc
      ((n + n : ℤ) : ZMod 2) = (2 : ZMod 2) * (n : ZMod 2) := by
        rw [Int.cast_add, two_mul]
      _ = 0 := by rw [h2, zero_mul]

end FarrellJonesAwayFrom2
