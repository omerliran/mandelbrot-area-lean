module

public import MandelbrotArea.OptimalVisit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A derivative ratio with a symmetric distance fraction
-/
open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section

namespace Optimal

open Real
variable {x y t b u v s r R : ℝ} {c : ℂ} {n i j m : ℕ}

public lemma scale (p : 0 < r) (l : 0 < R) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ (1+b)^2*(r+b*R) ≤
      b*R*((R^share+r^share)/R^share)^exponent := by
  obtain ⟨b,d,t,e⟩ := choose (div_pos p l)
  refine ⟨b,d,t.le,?_⟩
  have m := envelope d t
  rw [e,Real.div_rpow p.le l.le] at m
  rw [add_div,div_self (rpow_pos_of_pos l share).ne']
  have y := mul_le_mul_of_nonneg_right m l.le
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ l.ne'] at y
  linarith only [y]

public theorem segment (s : NoShort c n) (h : i < n)
    (p : 0 < R) (l : ∀ j < n-i, R ≤ dist (critical j c) (critical n c)) :
    ‖dyn c i‖ ≤
      ((R^share + dist (critical i c) (critical n c)^share)/R^share)^exponent *
        ‖dyn c n‖ := by
  by_cases k : critical i c = critical n c
  · rw [k,dist_self,Real.zero_rpow share_pos.ne',add_zero,
      div_self (rpow_pos_of_pos p share).ne',Real.one_rpow,one_mul]
    exact equal_segment s h k
  obtain ⟨b,d,u,e⟩ := scale (dist_pos.mpr k) p
  have w := segment_bound s h p l d u
  apply (mul_le_mul_iff_right₀ (mul_pos d p)).mp
  rw [← mul_assoc (b*R)]
  exact w.trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))

public theorem charge (s : NoShort c n) (h : i < n)
    (p : 0 < R) (l : ∀ j < n-i, R ≤ dist (critical j c) (critical n c))
    (a : 1 ≤ ((i:ℝ)+1)^exponent * ‖dyn c i‖)
    (d : ((n:ℝ)+1)^exponent * ‖dyn c n‖ < 1) :
    ((n:ℝ)+1)*R^share <
      ((i:ℝ)+1)*(R^share+dist (critical i c) (critical n c)^share) := by
  have k := rpow_pos_of_pos p share
  rw [← lt_div_iff₀ k,mul_div_assoc]
  apply (Real.rpow_lt_rpow_iff (by positivity) (by positivity) exponent_pos).mp
  rw [Real.mul_rpow (by positivity) (by positivity)]
  have j := a.trans (mul_le_mul_of_nonneg_left (segment s h p l)
    (by positivity : 0 ≤ ((i:ℝ)+1)^exponent))
  rw [← mul_assoc] at j
  exact lt_of_mul_lt_mul_right (d.trans_le j) (norm_nonneg _)

end Optimal

end
end MandelbrotArea.Periods.Renorm.Visits
