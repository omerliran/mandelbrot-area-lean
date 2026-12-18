module

public import MandelbrotArea.ThetaSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact integer multiplications from a priori small errors

Suppose v should be b², u should be v², y should be vx, and all
residuals have absolute value at most E. Redundant quadratic
relations make all these assignments exact once b exceeds 4E.
The argument works with nonnegative integers throughout.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic
noncomputable section


open Circuit.Test (join first last joined join_first join_last)
open ArithmeticTerm (truth digit Term)
open Atom (read)
variable {D n m s E v w u x y z b k : ℕ}

@[expose] public def Near (E x y : ℕ) := x ≤ y+E ∧ y ≤ x+E

public theorem near_of_loss {a c d : ℕ} (h : loss a b c d ≤ E) :
    Near E (a+b) (c*d) := by
  unfold loss at h
  have t (j : ℕ) : j ≤ j^2 := Nat.le_self_pow (by decide) _
  have f := t (a+b-c*d)
  have g := t (c*d-(a+b))
  unfold Near
  omega

public lemma Near.swap (h : Near E x y) : Near E y x := ⟨h.2,h.1⟩

public lemma Near.compose (p : Near E x y) (q : Near k y z) : Near (E+k) x z := by
  unfold Near at *
  omega

public lemma Near.times (p : Near E x y) (k : ℕ) : Near (E*k) (x*k) (y*k) :=
  ⟨by rw [← add_mul]; exact Nat.mul_le_mul_right _ p.1,
   by rw [← add_mul]; exact Nat.mul_le_mul_right _ p.2⟩

public lemma Near.cancel (q : Near E (x*k) (y*k)) (p : E < k) : x = y := by
  have a (i j : ℕ) (h : i*k ≤ j*k+E) : i ≤ j := by
    by_contra! d
    have l := Nat.mul_le_mul_right k d
    rw [Nat.succ_mul] at l
    omega
  exact le_antisymm (a _ _ q.1) (a _ _ q.2)

public lemma margin (g : Near E v (b*b)) (p : 4*E < b) : E + E*b < v := by
  have d := Nat.mul_le_mul_right b p
  rw [Nat.succ_mul] at d
  have f := Nat.le_mul_of_pos_right E (show 0 < b by omega)
  linarith [g.2]

public lemma exact_copy (g : Near E v (b*b)) (p : 4*E < b) (a : Near E u (v*v))
    (l : x ≤ b) (t : Near E (v*y) (u*x)) : y = v*x := by
  have e := t.compose (a.times x)
  rw [mul_comm v y,mul_assoc v v x,mul_comm v (v*x)] at e
  exact e.cancel (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left E l) _)
    (margin g p))

public theorem exact_scales (g : Near E v (b*b)) (p : 4*E < b)
    (t : Near E (v*(v*b)) (u*b)) (r : Near E u (b*(v*b))) :
    v = b*b ∧ u = v*v := by
  have f : E < v := by have := margin g p; omega
  rw [← mul_assoc] at t
  have j := t.swap.cancel (by omega)
  rw [j,mul_comm v b,← mul_assoc] at r
  exact ⟨r.cancel f,j⟩

end
end MandelbrotArea.LatticeTheta.Quartic
