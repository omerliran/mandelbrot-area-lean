module

public import MandelbrotArea.LocalCubicLapReturn
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# The least positive residue of a delayed return
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Laps
open Rate ReturnJet
variable {p w : ℂ} {U V : Set ℂ} {φ ψ f g : ℂ → ℂ}

/-- Write the time as completed laps followed by a phase indexed
from one. In particular the residue is positive even on exact laps. -/
public lemma residue (a : Phase c p m) (v : 512*‖mulAt c p (m+1)‖ ≤ 1)
    (j : Delayed c n q) (b : critical n c ≠ 0) :
    n+1 ≤ q*(n%(m+1)+1) := by
  by_contra! l
  have y := first a v (n/(m+1)) (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos m)))
  rw [Nat.mul_comm (n/(m+1)),Nat.mod_add_div] at y
  linarith only [j _ l,y,norm_pos_iff.mpr b]

public lemma count (a : Phase c p m) (v : 512*‖mulAt c p (m+1)‖ ≤ 1)
    (j : Delayed c n q) (b : critical n c ≠ 0) :
    n/(m+1) < q := by
  have y := residue a v j b
  by_contra! l
  have u : q*(n%(m+1)+1) ≤ n/(m+1)*(m+1) :=
    Nat.mul_le_mul l (Nat.mod_lt n (Nat.succ_pos m))
  exact (Nat.not_succ_le_self n) (y.trans (u.trans (Nat.div_mul_le_self _ _)))

public lemma two (a : Phase c p m) (v : 512*‖mulAt c p (m+1)‖ ≤ 1)
    (j : Delayed c n 2) (b : critical n c ≠ 0) (l : m ≤ n) :
    n = m ∨ n+1 = 2*(m+1) := by
  have u := residue a v j b
  have y : n%(m+1) < m+1 := Nat.mod_lt n (Nat.succ_pos m)
  rcases l.eq_or_lt with rfl|d
  · exact Or.inl rfl
  have f : m+1 ≤ (m+1)*(n/(m+1)) :=
    Nat.le_mul_of_pos_right _ ((Nat.div_pos d (Nat.succ_pos m)))
  have e := Nat.mod_add_div n (m+1)
  omega

end Laps

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
