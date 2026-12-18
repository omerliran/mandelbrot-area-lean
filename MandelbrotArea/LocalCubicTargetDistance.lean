module

public import MandelbrotArea.LocalCubicShare
public import MandelbrotArea.CriticalJump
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
# Distance to an earlier iterate at an arbitrary target
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Target
variable {w : ℕ → ℝ}

/-- A small derivative forces a nearby orbit value on the same side of zero.
The assumption concerns only the first n+1 periods. -/
public lemma separate (s : NoShort c (n+1)) (p : 0 < R)
    (f : ∀ i < n, R ≤ dist (critical i c) (critical n c)) :
    R ≤ 4*(‖critical n c‖ + R)^2*‖dyn c n‖ := by
  obtain ⟨g,t⟩ := Clear.lift p (fun i m ↦ by rw [← dist_eq_norm]; exact f i m)
  have l := congrArg norm t.slope
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le] at l
  by_contra! d
  have b : (‖critical n c‖ + R)^2 < ‖deriv g 0‖/4 := by
    apply lt_of_mul_lt_mul_right _ (norm_nonneg (dyn c n))
    linarith only [d,l]
  apply s (n+1) le_rfl
  apply disk_attracts (z:=c) (by positivity : 0 < (‖critical n c‖ + R)^2) b
  intro x m
  have k := koebe_quarter t.ana t.injective
  rw [t.mark] at k
  obtain ⟨z,l,rfl⟩ := k m
  have u : ‖(quad c)^[n] (g z)‖ ≤ ‖critical n c‖+R := by
    rw [t.solves _ l,Clear.target]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact add_le_add_right (mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp l)).le _
  rw [mem_closedBall,dist_eq_norm,iterate_succ_apply',quad,add_sub_cancel_right,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) u 2

public lemma approach (s : NoShort c (n+1)) (p : 0 < R) (q : R ≤ r)
    (t : ‖critical n c‖ ≤ 2*r) (h : 64*r^2*‖dyn c n‖ < R) :
    ∃ k, Near c n n k ∧ dist (critical k c) (critical n c) ≤ 64*r^2*‖dyn c n‖ := by
  have W (d : ℝ) (u : 0 < d) (v : d ≤ R)
      (e : ∀ i < n, d ≤ dist (critical i c) (critical n c)) :
      d ≤ 64*r^2*‖dyn c n‖ := by
    have y : ‖critical n c‖+d ≤ 4*r := by linarith only [t,v,q,p]
    have j := pow_le_pow_left₀ (by positivity) y 2
    linarith only [separate s u e,mul_le_mul_of_nonneg_right j (norm_nonneg (dyn c n)),
      mul_nonneg (sq_nonneg r) (norm_nonneg (dyn c n))]
  obtain ⟨i,a,b⟩ : ∃ i < n, dist (critical i c) (critical n c) < R := by
    by_contra! e
    exact h.not_ge (W _ p le_rfl e)
  obtain ⟨k,v⟩ := nearest c n (Nat.zero_lt_of_lt a)
  refine ⟨k,v,?_⟩
  rcases (dist_nonneg (x:=critical k c) (y:=critical n c)).eq_or_lt with e|e
  · rw [← e]; positivity
  exact W _ e ((v.2 i a).trans b.le) v.2

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
