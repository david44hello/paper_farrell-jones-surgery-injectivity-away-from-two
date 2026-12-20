-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Countable

@[expose] public section

namespace FarrellJonesAwayFrom2

open scoped BigOperators

/-! ### Section 2: Projection intertwiner -/

/-- Intertwiner `w = q p + (1 - q)(1 - p)` between two idempotents `p, q` (Section 2). -/
def intertwiner {R : Type*} [Ring R] (p q : R) : R :=
  q * p + (1 - q) * (1 - p)

/-! ### Section 3.2: Gu's column projection and idempotent defect -/

/-- Right idempotent defect `r = 1 - a^* a` in Gu's clutching column (Section 3.2). -/
def guDefect {R : Type*} [Ring R] [StarRing R] (a : R) : R :=
  1 - star a * a

/-- Left idempotent defect `s = 1 - a a^*` in Gu's clutching column (Section 3.2). -/
def guLeftDefect {R : Type*} [Ring R] [StarRing R] (a : R) : R :=
  1 - a * star a

/-- Ambient signature pairing `diag(1, -1, 1)` on three copies (Section 3.2). -/
def guPairing (R : Type*) [Ring R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![1, -1, 1]

/-- Gu's column `W = (r, a r / 2, a (1 + r / 2))^T` (Section 3.2). -/
def guColumn {R : Type*} [Ring R] [StarRing R] [Invertible (2 : R)] (a : R) :
    Matrix (Fin 3) (Fin 1) R :=
  !![guDefect a; a * guDefect a * ⅟(2 : R); a * (1 + guDefect a * ⅟(2 : R))]

/-- Adjoint column `W^♯ = W^* diag(1, -1, 1)` with respect to the signature pairing (Section 3.2). -/
def guColumnAdjoint {R : Type*} [Ring R] [StarRing R] [Invertible (2 : R)] (a : R) :
    Matrix (Fin 1) (Fin 3) R :=
  (guColumn a).conjTranspose * guPairing R

/-- Signature-pairing involution `M^♯ = J M^* J` for `J = diag(1, -1, 1)` (Section 3.2). -/
def guSharp {R : Type*} [Ring R] [StarRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R :=
  guPairing R * M.conjTranspose * guPairing R

/-- Gu's projection `F = W W^♯` on three copies (Section 3.2). -/
def guProj {R : Type*} [Ring R] [StarRing R] [Invertible (2 : R)] (a : R) :
    Matrix (Fin 3) (Fin 3) R :=
  guColumn a * guColumnAdjoint a

/-- Third-coordinate projection `e_3 = diag(0, 0, 1)` (Section 3.2). -/
def guE3 (R : Type*) [Ring R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![0, 0, 1]

/-! ### Section 3.2 and 3.3: Mass gaps and finite stabilizers -/

/-- The `j`-th mass gap `Δ_{j+1}(z) = (j + 1)(z(j) - z(j + 1))` (0-indexed, Section 3.2). -/
def massGap (z : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((j + 1 : ℕ) : ℝ) * (z j - z (j + 1))

/-- Left-translation stabilizer of a finite subset `S ⊆ G` (Section 3.3). -/
def leftStab {G : Type*} [Group G] (S : Finset G) : Subgroup G where
  carrier := {g : G | ∀ x : G, x ∈ S ↔ g * x ∈ S}
  one_mem' := by
    intro x
    simp
  mul_mem' := by
    intro a b ha hb x
    rw [mul_assoc, ← ha (b * x), ← hb x]
  inv_mem' := by
    intro a ha x
    have h := ha (a⁻¹ * x)
    rw [mul_inv_cancel_left] at h
    exact h.symm

/-- Left-translation stabilizer of an indexed tuple of finite subsets of `G` (Section 3.3). -/
def tupleStab {G : Type*} [Group G] {ι : Type*} (T : ι → Finset G) : Subgroup G :=
  ⨅ i, leftStab (T i)

/-! ### Section 4.2: Corner unitization and coset expansion -/

/-- Extra-unitization map `(x, t) ↦ (f x + t(1 - f 1), t)` in product coordinates `R × F`
for a corner map `f : R → S` (Section 4.2). -/
def cornerUnitMap {F R S : Type*} [CommRing F] [Ring R] [Ring S]
    [Algebra F R] [Algebra F S] (f : R → S) (p : R × F) : S × F :=
  (f p.1 + algebraMap F S p.2 * (1 - f 1), p.2)

/-- Diagonal left `G`-action on `S × (G ⧸ H)` (Section 4.2). -/
def diagCosetAct {G S : Type*} [Group G] [MulAction G S] (H : Subgroup G)
    (g : G) (p : S × (G ⧸ H)) : S × (G ⧸ H) :=
  (g • p.1, g • p.2)

/-- Stabilizer in `G` of a base index `(s₀, H) ∈ S × (G ⧸ H)` (Section 4.2). -/
def cosetBaseStab {G S : Type*} [Group G] [MulAction G S] (H : Subgroup G)
    (s₀ : S) : Subgroup G where
  carrier := {g : G | diagCosetAct H g (s₀, (QuotientGroup.mk 1 : G ⧸ H)) =
    (s₀, (QuotientGroup.mk 1 : G ⧸ H))}
  one_mem' := by
    change (1 • s₀, (1 : G) • (QuotientGroup.mk 1 : G ⧸ H)) = (s₀, (QuotientGroup.mk 1 : G ⧸ H))
    simp
  mul_mem' := by
    intro a b ha hb
    change ((a * b) • s₀, (a * b) • (QuotientGroup.mk 1 : G ⧸ H)) =
      (s₀, (QuotientGroup.mk 1 : G ⧸ H))
    have ha1 : a • s₀ = s₀ := congrArg Prod.fst ha
    have ha2 : a • (QuotientGroup.mk 1 : G ⧸ H) = (QuotientGroup.mk 1 : G ⧸ H) :=
      congrArg Prod.snd ha
    have hb1 : b • s₀ = s₀ := congrArg Prod.fst hb
    have hb2 : b • (QuotientGroup.mk 1 : G ⧸ H) = (QuotientGroup.mk 1 : G ⧸ H) :=
      congrArg Prod.snd hb
    simp [mul_smul, hb1, hb2, ha1, ha2]
  inv_mem' := by
    intro a ha
    change (a⁻¹ • s₀, a⁻¹ • (QuotientGroup.mk 1 : G ⧸ H)) = (s₀, (QuotientGroup.mk 1 : G ⧸ H))
    have ha1 : a • s₀ = s₀ := congrArg Prod.fst ha
    have ha2 : a • (QuotientGroup.mk 1 : G ⧸ H) = (QuotientGroup.mk 1 : G ⧸ H) :=
      congrArg Prod.snd ha
    apply Prod.ext
    · calc a⁻¹ • s₀ = a⁻¹ • (a • s₀) := by rw [ha1]
        _ = s₀ := inv_smul_smul a s₀
    · calc a⁻¹ • (QuotientGroup.mk 1 : G ⧸ H) =
            a⁻¹ • (a • (QuotientGroup.mk 1 : G ⧸ H)) := by rw [ha2]
        _ = (QuotientGroup.mk 1 : G ⧸ H) := inv_smul_smul a (QuotientGroup.mk 1 : G ⧸ H)

/-! ### Section 5.2: Complexification and 2×2 realification matrices -/

/-- Formal complexification `A_ℂ = A ⊕ iA` of a real `*`-ring `A` (Section 5.2). -/
@[ext]
structure Complexify (A : Type*) where
  re : A
  im : A

instance {A : Type*} [Zero A] : Zero (Complexify A) := ⟨⟨0, 0⟩⟩
instance {A : Type*} [Zero A] [One A] : One (Complexify A) := ⟨⟨1, 0⟩⟩
instance {A : Type*} [Add A] : Add (Complexify A) :=
  ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance {A : Type*} [Neg A] : Neg (Complexify A) :=
  ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance {A : Type*} [Sub A] : Sub (Complexify A) :=
  ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance {A : Type*} [Mul A] [Add A] [Sub A] : Mul (Complexify A) :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance {A : Type*} [Star A] [Neg A] : Star (Complexify A) :=
  ⟨fun x => ⟨star x.re, -star x.im⟩⟩

/-- Canonical inclusion `c : A → A_ℂ`, `a ↦ a + 0i` (Section 5.2). -/
def complexifyIncl {A : Type*} [Zero A] (a : A) : Complexify A :=
  ⟨a, 0⟩

/-- Realification matrix `r(a + ib) = [[a, -b], [b, a]]` in `M_2(A)` (Section 5.2). -/
def realifyMatrix {A : Type*} [Neg A] (z : Complexify A) : Matrix (Fin 2) (Fin 2) A :=
  !![z.re, -z.im; z.im, z.re]

end FarrellJonesAwayFrom2
