module

public import MandelbrotArea.QuarticSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Bounding the number of failed assignments

If the residual energy is E > 0, every coordinate is smaller than
(5 E)^4 and hence than 2^(20 E). The new coefficient of the energy
depends only on the number of coordinates.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic
noncomputable section


open Circuit.Test (join first last joined join_first join_last)
open ArithmeticTerm (truth digit Term)
open Atom (read)
variable {D n m s E v w u x y z b k : ℕ}

variable {X Y : Fin D → ℕ} {l : List (Gate (Option (Fin D)))} {t : Template}

public theorem budget_box (g : Budget v u E X Y) (h : B X ≤ 4*E) (p : 0 < E) :
    v < (5*E)^4 ∧ u < (5*E)^4 ∧ ∀ i, X i < (5*E)^4 ∧ Y i < (5*E)^4 := by
  have p2 := Nat.le_self_pow (show (2:ℕ) ≠ 0 by decide) E
  have p3 := Nat.pow_le_pow_right p (by decide : 2 ≤ 3)
  have p4 := Nat.pow_le_pow_right p (by decide : 3 ≤ 4)
  have a : v ≤ 17*E^2 := by linarith [g.low.1,Nat.mul_le_mul h h]
  have b : u ≤ 290*E^4 := by linarith [g.high.1,Nat.mul_le_mul a a]
  refine ⟨by linarith,by linarith,fun i ↦ ?_⟩
  have e := (low_bound X i).trans h
  exact ⟨by linarith,by linarith [(g.plain i).1,Nat.mul_le_mul a e]⟩

public theorem small_box (a : total v u s X Y l = E) (z : E ≠ 0) :
    v < 2^(20*E) ∧ u < 2^(20*E) ∧ ∀ i, X i < 2^(20*E) ∧ Y i < 2^(20*E) := by
  have t := budget_box (budget a.le) (invalid a z) (Nat.pos_of_ne_zero z)
  have b : (5*E)^4 ≤ 2^(20*E) := by
    rw [show 20*E = (5*E)*4 by omega,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=5*E)).le _
  exact ⟨t.1.trans_le b,t.2.1.trans_le b,fun i ↦
    ⟨(t.2.2 i).1.trans_le b,(t.2.2 i).2.trans_le b⟩⟩

@[expose] public def size (D : ℕ) := D+(D+2)

@[expose] public def weight (D : ℕ) := 3+20*size D

@[expose] public def radix (D n : ℕ) := 2^((n-3)/size D)

public theorem radix_bound (D n : ℕ) : radix D n ^ size D ≤ 2^(n-3) := by
  rw [radix,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

public theorem radix_pos (D n : ℕ) : 0 < radix D n := by unfold radix; positivity

public theorem fits (p : 0 < E) (h : weight D * E ≤ n) :
    3 ≤ n ∧ 2^(20*E) ≤ radix D n := by
  rw [weight,add_mul,mul_assoc,mul_comm (size D),← mul_assoc] at h
  refine ⟨by omega,Nat.pow_le_pow_right (by decide) ?_⟩
  exact (Nat.le_div_iff_mul_le (show 0 < size D by unfold size; omega)).mpr (by omega)

end
end MandelbrotArea.LatticeTheta.Quartic
