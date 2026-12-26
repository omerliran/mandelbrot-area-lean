module

public import MandelbrotArea.OpenSeamBasic

/-!
# Nonvanishing of the tapered perturbation on the outer annulus
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {f : ℂ → ℂ} {y z : ℂ} {r : ℝ}

public theorem seamDiff_ne (h : z ∈ closedBall (0 : ℂ) 1)
    (l : r ≤ ‖f z - f (seamBack z)‖) (s : ‖y - f 0‖ < r) :
    seamDiff f y z ≠ 0 := by
  intro e
  rw [seamDiff, sub_eq_zero] at e
  rw [e, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (seamScale_le h))] at l
  exact s.not_ge (l.trans (mul_le_of_le_one_left (norm_nonneg _)
    (sub_le_self _ (seamScale_nonneg z))))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
