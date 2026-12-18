module

public import MandelbrotArea.SharpSnap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Quartic bounds for the cost of a quadratic gate
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

open LatticeTheta

variable {a b c d A B : ℝ} {α : Type}

@[expose] public def fault (a b c d : ℝ) :=
  8*((a+b-c*d)^2 + ripple a ^ 2 + ripple b ^ 2 +
    c^2*ripple d ^ 2 + d^2*ripple c ^ 2 + ripple c ^ 2*ripple d ^ 2)

public lemma join (u : a^2 ≤ A) (v : b^2 ≤ B) : (a-b)^2 ≤ 2*(A+B) := by
  linarith only [u,v,sq_nonneg (a+b)]

public lemma fault_bound (p : 0 ≤ a) (q : 0 ≤ b) (u : 0 ≤ c) (v : 0 ≤ d) :
    ((snap a:ℝ) + snap b - (snap c:ℝ)*snap d)^2 ≤ fault a b c d := by
  let x := a-(snap a:ℝ)
  let y := b-(snap b:ℝ)
  let z := c-(snap c:ℝ)
  let w := d-(snap d:ℝ)
  have f : (snap a:ℝ) + snap b - (snap c:ℝ)*snap d =
      ((a+b-c*d)-x - (y-c*w)) - ((z*w-d*z) - ((0:ℝ)-0)) := by
    unfold x y z w;ring
  have l : (c*w)^2 ≤ c^2*ripple d ^ 2 := by
    rw [mul_pow];exact mul_le_mul_of_nonneg_left (error v) (sq_nonneg _)
  have k : (d*z)^2 ≤ d^2*ripple c ^ 2 := by
    rw [mul_pow];exact mul_le_mul_of_nonneg_left (error u) (sq_nonneg _)
  have j : (z*w)^2 ≤ ripple c ^ 2*ripple d ^ 2 := by
    rw [mul_pow];exact mul_le_mul (error u) (error v) (sq_nonneg _) (sq_nonneg _)
  rw [f]
  apply le_trans (join (join (join le_rfl (error p)) (join (error q) l))
    (join (join j k) (join (show (0:ℝ)^2 ≤ 0 by simp) (show (0:ℝ)^2 ≤ 0 by simp))))
  unfold fault
  exact le_of_eq (by ring)

@[expose] public def get (x : α → ℝ) : Atom α → ℝ := Sum.elim x Nat.cast
@[expose] public def grid (x : α → ℝ) : α → ℕ := snap ∘ x
@[expose] public def fee (x : α → ℝ) (g : Gate α) :=
  fault (get x g.a) (get x g.b) (get x g.c) (get x g.d)

public lemma fee_nonneg (x : α → ℝ) (g : Gate α) : 0 ≤ fee x g := by
  unfold fee fault;positivity

public lemma snap_nat (n : ℕ) : snap n = n := by simp [snap]

public lemma snap_get (x : α → ℝ) (i : Atom α) :
    snap (get x i) = Atom.read (grid x) i := by
  cases i with
  | inl j => rfl
  | inr n => exact snap_nat n

public lemma get_pos {x : α → ℝ} (u : ∀ i, 0 ≤ x i) (i : Atom α) : 0 ≤ get x i := by
  cases i with
  | inl j => exact u j
  | inr n => exact Nat.cast_nonneg n

public lemma fee_ok {x : α → ℝ} (u : ∀ i, 0 ≤ x i) {g : Gate α}
    (v : fee x g < 1) : Gate.ok (grid x) g := by
  have a := (fault_bound (get_pos u g.a) (get_pos u g.b) (get_pos u g.c)
    (get_pos u g.d)).trans_lt v
  rw [snap_get,snap_get,snap_get,snap_get,← Nat.cast_add,← Nat.cast_mul] at a
  unfold Gate.ok
  generalize Atom.read (grid x) g.a + Atom.read (grid x) g.b = m at *
  generalize Atom.read (grid x) g.c * Atom.read (grid x) g.d = n at *
  rcases lt_trichotomy m n with p|p|p
  · have t : (m:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt p
    nlinarith only [a,t]
  · exact p
  have t : (n:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt p
  nlinarith only [a,t]

@[expose] public def lattice (x : α → ℕ) : α → ℝ := fun i ↦ x i

public lemma lattice_get (x : α → ℕ) (i : Atom α) : get (lattice x) i = Atom.read x i := by
  cases i <;> rfl

public lemma fee_zero {x : α → ℕ} {g : Gate α} (p : Gate.ok x g) : fee (lattice x) g = 0 := by
  simp only [fee,fault,lattice_get,ripple_nat,← Nat.cast_add,← Nat.cast_mul]
  unfold Gate.ok at p
  rw [p]
  ring

end
end MandelbrotArea.Sharp
