module

public import MandelbrotArea.ShoreStripBasic

/-!
# The negative real ray and the top boundary of the logarithmic strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {L₀ R₀ z : ℂ} {t : ℝ}

public theorem level_lid (i : t < 0) : (level (t:ℂ)).im = 1 := by
  rw [level, Complex.div_ofReal_im, Complex.log_im, Complex.arg_ofReal_of_neg i,
    div_self Real.pi_ne_zero]

public theorem Ends.source_unit (d : Ends L₀ R₀) (t : ℝ) : ‖source L₀ R₀ (t:ℂ)‖ = 1 := by
  have e : ((flatten R₀ L₀).re : ℂ) = flatten R₀ L₀ := Complex.ext rfl d.zero_im.symm
  simpa only [arcPoint, Complex.ofReal_add, e, source] using
    arcPoint_unit d.right (t + (flatten R₀ L₀).re)

public theorem Ends.source_avoids (d : Ends L₀ R₀) (i : 0 ≤ z.im) :
    source L₀ R₀ z ≠ R₀ := by
  apply bend_miss d.right
  intro e
  have h := congrArg Complex.im e
  rw [Complex.add_im, Complex.add_im, d.zero_im, add_zero, Complex.I_im, Complex.zero_im] at h
  exact (add_pos_of_nonneg_of_pos i one_pos).ne' h

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
