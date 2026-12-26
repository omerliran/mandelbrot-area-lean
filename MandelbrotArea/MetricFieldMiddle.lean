module

public import MandelbrotArea.MetricFieldBasic

/-!
# The logarithmic metric identity on the middle line of the strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {L₀ R₀ z : ℂ} {P : ℂ → ℂ} {U : Set ℂ}

public theorem Ends.strip_log (d : Ends L₀ R₀) (p₀ : Projection U P) (o : IsOpen U)
    (i : z ∈ band 1) :
    logDensity P (projectStrip P L₀ R₀ z) +
      Real.log ‖deriv (projectStrip P L₀ R₀) z‖ = Real.log (bandDensity z) := by
  have m := d.strip_metric p₀ o i
  have n := (bandDensity_pos i).ne'
  rw [← m] at n
  rw [logDensity,← m,Real.log_mul (left_ne_zero_of_mul n) (right_ne_zero_of_mul n)]

public theorem Ends.middle_zero (d : Ends L₀ R₀) (p₀ : Projection U P) (o : IsOpen U)
    (i : z.im = 1/2) :
    HasFDerivAt (fun w => logDensity P (projectStrip P L₀ R₀ w) +
      Real.log ‖deriv (projectStrip P L₀ R₀) w‖) (0 : ℂ →L[ℝ] ℝ) z := by
  have j : z ∈ band 1 := ⟨i.symm ▸ half_pos zero_lt_one,i.symm ▸ half_lt_self zero_lt_one⟩
  apply (band_log_middle i).congr_of_eventuallyEq
  filter_upwards [(band_open 1).mem_nhds j] with w h
  exact d.strip_log p₀ o h

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
