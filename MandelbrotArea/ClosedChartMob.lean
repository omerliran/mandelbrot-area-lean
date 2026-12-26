module

public import MandelbrotArea.ClosedChartBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Recentering a closed chart by a disk automorphism
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {x : ℂ}

public theorem mob_chart (a : x ∈ disk) : ClosedChart (mobius x) (closedBall 0 1) := by
  obtain ⟨-,m,b⟩ := mob_closed a
  have h := mem_ball_zero_iff.mp a
  have r : ‖x‖ * (2 - ‖x‖) < 1 := by linarith [sq_pos_of_pos (sub_pos.mpr h)]
  have d (z : ℂ) (i : z ∈ ball (0:ℂ) (2 - ‖x‖)) : 1 - conj x * z ≠ 0 := by
    have q : ‖conj x * z‖ < 1 := by
      rw [norm_mul,Complex.norm_conj]
      exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp i).le (norm_nonneg x)).trans_lt r
    apply sub_ne_zero.mpr
    intro e
    rw [← e,norm_one] at q
    exact lt_irrefl _ q
  refine ⟨⟨2 - ‖x‖,by linarith,?_,?_⟩,Subset.antisymm m.image_subset ?_⟩
  · intro z i
    exact (analyticAt_const.sub analyticAt_id).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (d z i)
  · intro y i z j e
    rw [mobius_def,mobius_def,div_eq_div_iff (d y i) (d z j)] at e
    apply mul_left_cancel₀ (mobius_denom_ne_zero h h)
    linear_combination -e
  · exact fun z j => ⟨mobius x z,m j,b z j⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
