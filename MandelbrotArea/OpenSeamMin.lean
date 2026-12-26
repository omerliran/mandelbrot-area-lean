module

public import MandelbrotArea.OpenSeamBasic

/-!
# Uniform separation from the tapered antipodal image on the outer annulus
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {f : ℂ → ℂ}

public theorem seam_min (c : ContinuousOn f (closedBall 0 1))
    (i : InjOn f (closedBall 0 1)) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ closedBall (0 : ℂ) 1, 1/2 ≤ ‖z‖ →
      r ≤ ‖f z - f (seamBack z)‖ := by
  let A := closedBall (0 : ℂ) 1 ∩ {z : ℂ | 1/2 ≤ ‖z‖}
  have k : IsCompact A :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have cont : ContinuousOn (fun z => ‖f z - f (seamBack z)‖) A :=
    (c.sub (c.comp seamBack_cont.continuousOn seamBack_maps)).norm.mono inter_subset_left
  have pos (z : ℂ) (hz : z ∈ A) : 0 < ‖f z - f (seamBack z)‖ := by
    have ne : z ≠ 0 := norm_pos_iff.mp ((half_pos one_pos).trans_le hz.2)
    exact norm_pos_iff.mpr (sub_ne_zero.mpr fun eq =>
      seamBack_ne ne (i (seamBack_maps hz.1) hz.1 eq.symm))
  obtain ⟨r, hr, bound⟩ := k.exists_forall_le' cont pos
  exact ⟨r, hr, fun z h l => bound z ⟨h, l⟩⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
