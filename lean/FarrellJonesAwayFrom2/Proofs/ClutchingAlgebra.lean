-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FarrellJonesAwayFrom2.Defs.AlgebraicCore
public import Mathlib.Algebra.Ring.Invertible
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace FarrellJonesAwayFrom2

/-! ### Section 2: Projection intertwiner -/

/-- Section 2 (Projection intertwiner): For idempotents `p, q` in any ring,
`w = q p + (1 - q)(1 - p)` intertwines `p` and `q`: `w p = q w = q p`. -/
theorem projection_intertwiner_eq_proof {R : Type*} [Ring R] (p q : R)
    (hp : p * p = p) (hq : q * q = q) :
    intertwiner p q * p = q * intertwiner p q ∧ intertwiner p q * p = q * p := by
  have hp0 : (1 - p) * p = 0 := by
    rw [sub_mul, one_mul, hp, sub_self]
  have hq0 : q * (1 - q) = 0 := by
    rw [mul_sub, mul_one, hq, sub_self]
  have h1 : intertwiner p q * p = q * p := by
    unfold intertwiner
    rw [add_mul, mul_assoc, hp, mul_assoc, hp0, mul_zero, add_zero]
  have h2 : q * intertwiner p q = q * p := by
    unfold intertwiner
    rw [mul_add, ← mul_assoc, hq, ← mul_assoc, hq0, zero_mul, add_zero]
  exact ⟨h1.trans h2.symm, h1⟩

/-! ### Section 3.2: Gu's column projection and unitary clutching defect -/

private lemma star_two {R : Type*} [Ring R] [StarRing R] : star (2 : R) = 2 := by
  rw [← one_add_one_eq_two, star_add, star_one]

private lemma star_invOf_two {R : Type*} [Ring R] [StarRing R] [Invertible (2 : R)] :
    star (⅟(2 : R)) = ⅟(2 : R) := by
  calc
    star (⅟(2 : R)) = star (⅟(2 : R)) * 1 := (mul_one _).symm
    _ = star (⅟(2 : R)) * ((2 : R) * ⅟(2 : R)) := by rw [mul_invOf_self]
    _ = (star (⅟(2 : R)) * star (2 : R)) * ⅟(2 : R) := by rw [star_two, mul_assoc]
    _ = star ((2 : R) * ⅟(2 : R)) * ⅟(2 : R) := by rw [← star_mul]
    _ = ⅟(2 : R) := by rw [mul_invOf_self, star_one, one_mul]

private lemma comm_invOf_two {R : Type*} [Ring R] [Invertible (2 : R)] (x : R) :
    x * ⅟(2 : R) = ⅟(2 : R) * x := by
  have h2 : (2 : R) * x = x * 2 := by
    rw [← one_add_one_eq_two, add_mul, mul_add, one_mul, mul_one]
  calc
    x * ⅟(2 : R) = ⅟(2 : R) * ((2 : R) * x) * ⅟(2 : R) := by
      rw [← mul_assoc, invOf_mul_self, one_mul]
    _ = ⅟(2 : R) * (x * 2) * ⅟(2 : R) := by rw [h2]
    _ = ⅟(2 : R) * x := by rw [mul_assoc, mul_assoc, mul_invOf_self, mul_one]

private lemma invOf_two_add_self {R : Type*} [Ring R] [Invertible (2 : R)] :
    ⅟(2 : R) + ⅟(2 : R) = 1 := by
  calc
    ⅟(2 : R) + ⅟(2 : R) = (1 + 1) * ⅟(2 : R) := by rw [add_mul, one_mul]
    _ = (2 : R) * ⅟(2 : R) := by rw [one_add_one_eq_two]
    _ = 1 := mul_invOf_self (2 : R)

private lemma star_guDefect {R : Type*} [Ring R] [StarRing R] (a : R) :
    star (guDefect a) = guDefect a := by
  unfold guDefect
  rw [star_sub, star_one, star_mul, star_star]

private lemma gu_scalar_identity {R : Type*} [Ring R] [Invertible (2 : R)] (r : R) :
    r * r + -(⅟(2 : R) * r * (1 - r) * r * ⅟(2 : R)) +
      (1 + ⅟(2 : R) * r) * (1 - r) * (1 + r * ⅟(2 : R)) = 1 := by
  set h : R := ⅟(2 : R)
  have hh : h + h = 1 := invOf_two_add_self
  have hcomm : ∀ x : R, x * h = h * x := comm_invOf_two
  have hterm1 : h * r * (1 - r) * r * h = r * r * (h * h) - r * r * r * (h * h) := by
    calc
      h * r * (1 - r) * r * h
          = (r * h) * (1 - r) * r * h := by rw [← hcomm r]
      _ = r * (h * (1 - r)) * r * h := by simp only [mul_assoc]
      _ = r * ((1 - r) * h) * r * h := by rw [← hcomm (1 - r)]
      _ = r * (1 - r) * (h * r) * h := by simp only [mul_assoc]
      _ = r * (1 - r) * (r * h) * h := by rw [← hcomm r]
      _ = r * (1 - r) * r * (h * h) := by simp only [mul_assoc]
      _ = (r - r * r) * r * (h * h) := by rw [mul_sub, mul_one]
      _ = (r * r - r * r * r) * (h * h) := by rw [sub_mul]
      _ = r * r * (h * h) - r * r * r * (h * h) := by rw [sub_mul]
  have hterm2 :
      (1 + h * r) * (1 - r) * (1 + r * h) =
        1 - r * r + r * r * (h * h) - r * r * r * (h * h) := by
    have hstep1 : (1 + h * r) * (1 - r) = 1 - r + r * h - r * r * h := by
      rw [add_mul, one_mul, mul_sub, mul_one, ← hcomm r, mul_assoc, ← hcomm r, ← mul_assoc]
      abel
    have hstep2 :
        (1 - r + r * h - r * r * h) * (r * h) =
          r * h - r * r * h + r * r * (h * h) - r * r * r * (h * h) := by
      have hrh : r * h * (r * h) = r * r * (h * h) := by
        calc
          r * h * (r * h) = r * (h * r) * h := by simp only [mul_assoc]
          _ = r * (r * h) * h := by rw [← hcomm r]
          _ = r * r * (h * h) := by simp only [mul_assoc]
      have hrrh : r * r * h * (r * h) = r * r * r * (h * h) := by
        calc
          r * r * h * (r * h) = r * r * (h * r) * h := by simp only [mul_assoc]
          _ = r * r * (r * h) * h := by rw [← hcomm r]
          _ = r * r * r * (h * h) := by simp only [mul_assoc]
      rw [sub_mul, add_mul, sub_mul, one_mul, ← mul_assoc r r h, hrh, hrrh]
    rw [hstep1, mul_add, mul_one, hstep2]
    have hrh2 : r * h + r * h = r := by
      rw [← mul_add, hh, mul_one]
    have hrrh2 : r * r * h + r * r * h = r * r := by
      rw [← mul_add, hh, mul_one]
    calc
      1 - r + r * h - r * r * h +
          (r * h - r * r * h + r * r * (h * h) - r * r * r * (h * h))
          = 1 - r + (r * h + r * h) - (r * r * h + r * r * h) +
              r * r * (h * h) - r * r * r * (h * h) := by abel
      _ = 1 - r + r - r * r + r * r * (h * h) - r * r * r * (h * h) := by
          rw [hrh2, hrrh2]
      _ = 1 - r * r + r * r * (h * h) - r * r * r * (h * h) := by abel
  rw [hterm1, hterm2]
  abel

/-- Section 3.2 (Gu's column inner product): Over any `*`-ring with `2` invertible,
`W^♯ W = 1` for `W = (r, a r / 2, a(1 + r / 2))^T` with `r = 1 - a^* a` and pairing `diag(1, -1, 1)`. -/
theorem gu_column_inner_product_proof {R : Type*} [Ring R] [StarRing R] [Invertible (2 : R)]
    (a : R) :
    guColumnAdjoint a * guColumn a = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [guColumnAdjoint, guColumn, guPairing, Matrix.mul_apply, Fin.sum_univ_three,
    star_guDefect, star_invOf_two]
  have hstar_a : star a * a = 1 - guDefect a := by
    unfold guDefect
    abel
  have h1 :
      -(⅟(2 : R) * (guDefect a * star a) * (a * guDefect a * ⅟(2 : R))) =
        -(⅟(2 : R) * guDefect a * (1 - guDefect a) * guDefect a * ⅟(2 : R)) := by
    congr 1
    calc
      ⅟(2 : R) * (guDefect a * star a) * (a * guDefect a * ⅟(2 : R))
          = ⅟(2 : R) * guDefect a * (star a * a) * guDefect a * ⅟(2 : R) := by
            simp only [mul_assoc]
      _ = ⅟(2 : R) * guDefect a * (1 - guDefect a) * guDefect a * ⅟(2 : R) := by
            rw [hstar_a]
  have h2 :
      (1 + ⅟(2 : R) * guDefect a) * star a * (a * (1 + guDefect a * ⅟(2 : R))) =
        (1 + ⅟(2 : R) * guDefect a) * (1 - guDefect a) * (1 + guDefect a * ⅟(2 : R)) := by
    calc
      (1 + ⅟(2 : R) * guDefect a) * star a * (a * (1 + guDefect a * ⅟(2 : R)))
          = (1 + ⅟(2 : R) * guDefect a) * (star a * a) * (1 + guDefect a * ⅟(2 : R)) := by
            simp only [mul_assoc]
      _ = (1 + ⅟(2 : R) * guDefect a) * (1 - guDefect a) * (1 + guDefect a * ⅟(2 : R)) := by
            rw [hstar_a]
  rw [h1, h2]
  exact gu_scalar_identity (guDefect a)

private lemma guPairing_conjTranspose {R : Type*} [Ring R] [StarRing R] :
    (guPairing R).conjTranspose = guPairing R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [guPairing]

private lemma guPairing_mul_self {R : Type*} [Ring R] :
    guPairing R * guPairing R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [guPairing, Matrix.mul_apply, Fin.sum_univ_three]

/-- Section 3.2 (Gu's projection): `F = W W^♯` is an idempotent self-adjoint matrix for the
signature pairing `J = diag(1, -1, 1)`, and its `(2, 2)` entry equals `(1 - s)(1 + s/2)^2`
where `s = 1 - a a^*`. -/
theorem gu_proj_idempotent_and_selfadjoint_proof {R : Type*} [Ring R] [StarRing R]
    [Invertible (2 : R)] (a : R) :
    guProj a * guProj a = guProj a ∧
    guSharp (guProj a) = guProj a ∧
    guProj a 2 2 = (1 - guLeftDefect a) * (1 + guLeftDefect a * ⅟(2 : R)) *
      (1 + guLeftDefect a * ⅟(2 : R)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold guProj
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (guColumnAdjoint a),
      gu_column_inner_product_proof a, Matrix.one_mul]
  · unfold guSharp guProj guColumnAdjoint
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, guPairing_conjTranspose,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, guPairing_mul_self, Matrix.one_mul,
      Matrix.mul_assoc]
  · simp [guProj, guColumnAdjoint, guColumn, guPairing, Matrix.mul_apply, Fin.sum_univ_three,
      star_guDefect, star_invOf_two]
    have har : a * guDefect a = guLeftDefect a * a := by
      unfold guDefect guLeftDefect
      rw [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
    have hstep : a * (1 + guDefect a * ⅟(2 : R)) = (1 + guLeftDefect a * ⅟(2 : R)) * a := by
      rw [mul_add, add_mul, mul_one, one_mul, ← mul_assoc, har, mul_assoc, comm_invOf_two a,
        ← mul_assoc]
    have hstep' : a * (1 + ⅟(2 : R) * guDefect a) = (1 + guLeftDefect a * ⅟(2 : R)) * a := by
      rw [← comm_invOf_two (guDefect a), hstep]
    have haa : a * star a = 1 - guLeftDefect a := by
      unfold guLeftDefect
      abel
    have hcomm_s :
        (1 + guLeftDefect a * ⅟(2 : R)) * (1 - guLeftDefect a) =
          (1 - guLeftDefect a) * (1 + guLeftDefect a * ⅟(2 : R)) := by
      set s := guLeftDefect a
      have hs : s * ⅟(2 : R) * s = s * (s * ⅟(2 : R)) := by
        rw [mul_assoc, comm_invOf_two s, ← mul_assoc]
      rw [add_mul, mul_add, one_mul, mul_one, mul_sub, sub_mul, mul_one, one_mul, hs]
    calc
      a * (1 + guDefect a * ⅟(2 : R)) * ((1 + ⅟(2 : R) * guDefect a) * star a)
          = (1 + guLeftDefect a * ⅟(2 : R)) * (a * (1 + ⅟(2 : R) * guDefect a)) * star a := by
            rw [hstep]
            simp only [mul_assoc]
      _ = (1 + guLeftDefect a * ⅟(2 : R)) * ((1 + guLeftDefect a * ⅟(2 : R)) * a) * star a := by
            rw [hstep']
      _ = (1 + guLeftDefect a * ⅟(2 : R)) * (1 + guLeftDefect a * ⅟(2 : R)) * (a * star a) := by
            simp only [mul_assoc]
      _ = (1 + guLeftDefect a * ⅟(2 : R)) *
            ((1 + guLeftDefect a * ⅟(2 : R)) * (1 - guLeftDefect a)) := by
            rw [haa, mul_assoc]
      _ = (1 + guLeftDefect a * ⅟(2 : R)) *
            ((1 - guLeftDefect a) * (1 + guLeftDefect a * ⅟(2 : R))) := by
            rw [hcomm_s]
      _ = (1 - guLeftDefect a) * (1 + guLeftDefect a * ⅟(2 : R)) *
            (1 + guLeftDefect a * ⅟(2 : R)) := by
            rw [← mul_assoc, hcomm_s]

/-- Section 3.2 (Unitary clutching defect): For `a = 1 + v(u - 1)` with `v^* = v`,
`u^* u = u u^* = 1`, and `u, u^*` commuting with `v`, both defects satisfy
`1 - a^* a = 1 - a a^* = -(u^* - 1)(u - 1)(v^2 - v)`. -/
theorem gu_unitary_defect_identity_proof {R : Type*} [Ring R] [StarRing R] (v u : R)
    (hv : star v = v) (hu1 : star u * u = 1) (hu2 : u * star u = 1)
    (hcomm1 : u * v = v * u) (hcomm2 : star u * v = v * star u) :
    guDefect (1 + v * (u - 1)) = -((star u - 1) * (u - 1)) * (v * v - v) ∧
    guLeftDefect (1 + v * (u - 1)) = -((star u - 1) * (u - 1)) * (v * v - v) := by
  have hcomm_u1 : (u - 1) * v = v * (u - 1) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hcomm1]
  have hcomm_su1 : (star u - 1) * v = v * (star u - 1) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hcomm2]
  have hstar_a : star (1 + v * (u - 1)) = 1 + (star u - 1) * v := by
    rw [star_add, star_one, star_mul, star_sub, star_one, hv]
  have hquad1 : (star u - 1) * (u - 1) = -((u - 1) + (star u - 1)) := by
    rw [sub_mul, mul_sub, mul_sub, hu1, one_mul, mul_one, mul_one]
    abel
  have hquad2 : (u - 1) * (star u - 1) = (star u - 1) * (u - 1) := by
    rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub, hu1, hu2,
      one_mul, mul_one, mul_one, one_mul, mul_one]
    abel
  set c : R := (star u - 1) * (u - 1)
  refine ⟨?_, ?_⟩
  · unfold guDefect
    rw [hstar_a, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul]
    have hcross : (star u - 1) * v * (v * (u - 1)) = c * (v * v) := by
      calc
        (star u - 1) * v * (v * (u - 1))
            = (star u - 1) * (v * (v * (u - 1))) := by simp only [mul_assoc]
        _ = (star u - 1) * (v * ((u - 1) * v)) := by rw [← hcomm_u1]
        _ = (star u - 1) * ((v * (u - 1)) * v) := by simp only [mul_assoc]
        _ = (star u - 1) * (((u - 1) * v) * v) := by rw [← hcomm_u1]
        _ = c * (v * v) := by simp only [c, mul_assoc]
    rw [hcross, ← hcomm_u1]
    have hlin : (u - 1) * v + (star u - 1) * v = -c * v := by
      rw [← add_mul, show c = -((u - 1) + (star u - 1)) from hquad1, neg_neg]
    calc
      1 - (1 + (u - 1) * v + ((star u - 1) * v + c * (v * v)))
          = -(((u - 1) * v + (star u - 1) * v) + c * (v * v)) := by abel
      _ = -(-c * v + c * (v * v)) := by rw [hlin]
      _ = -c * (v * v - v) := by
          rw [neg_mul, neg_mul, mul_sub]
          abel
  · unfold guLeftDefect
    rw [hstar_a, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul]
    have hcross : v * (u - 1) * ((star u - 1) * v) = c * (v * v) := by
      calc
        v * (u - 1) * ((star u - 1) * v)
            = (u - 1) * v * ((star u - 1) * v) := by rw [← hcomm_u1]
        _ = (u - 1) * (v * (star u - 1)) * v := by simp only [mul_assoc]
        _ = (u - 1) * ((star u - 1) * v) * v := by rw [← hcomm_su1]
        _ = (u - 1) * (star u - 1) * (v * v) := by simp only [mul_assoc]
        _ = c * (v * v) := by rw [hquad2]
    rw [hcross, ← hcomm_u1]
    have hlin : (star u - 1) * v + (u - 1) * v = -c * v := by
      rw [← add_mul, add_comm, show c = -((u - 1) + (star u - 1)) from hquad1, neg_neg]
    calc
      1 - (1 + (star u - 1) * v + ((u - 1) * v + c * (v * v)))
          = -(((star u - 1) * v + (u - 1) * v) + c * (v * v)) := by abel
      _ = -(-c * v + c * (v * v)) := by rw [hlin]
      _ = -c * (v * v - v) := by
          rw [neg_mul, neg_mul, mul_sub]
          abel

end FarrellJonesAwayFrom2
