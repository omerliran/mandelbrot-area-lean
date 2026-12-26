module

public import MandelbrotArea.ShoreStripBasic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The principal logarithm on the upper half-plane and positive ray
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {w : ℂ} {t k : ℝ}

public theorem level_band (i : 0 < w.im) : level w ∈ band 1 := by
  have a : 0 < w.arg := (Complex.arg_nonneg_iff.mpr i.le).lt_of_ne
    (fun e => i.ne' (Complex.arg_eq_zero_iff.mp e.symm).2)
  have b := Complex.arg_lt_pi_iff.mpr (Or.inr i.ne')
  simp only [band,mem_ofPred_eq,level,Complex.div_ofReal_im,Complex.log_im]
  exact ⟨div_pos a Real.pi_pos,(div_lt_one Real.pi_pos).mpr b⟩

public theorem level_axis (i : 0 < t) : level (t:ℂ) ∈ axis := by
  rw [axis,mem_ofPred_eq,level,Complex.div_ofReal_im,Complex.log_im,
    Complex.arg_ofReal_of_nonneg i.le,zero_div]

public theorem level_regular (i : 0 < w.im ∨ ∃ t : ℝ, 0 < t ∧ w = t) :
    AnalyticAt ℂ level w := by
  have h : w ∈ Complex.slitPlane := by
    rcases i with a|⟨t,a,rfl⟩
    · exact Complex.mem_slitPlane_iff.mpr (Or.inr a.ne')
    exact Complex.ofReal_mem_slitPlane.mpr a
  exact (analyticAt_clog h).div_const

public theorem level_scale (i : 0 < k) (j : w ≠ 0) :
    level ((k:ℂ) * w) = level w + (stride k : ℂ) := by
  rw [level,level,stride,Complex.log_ofReal_mul i j,add_div,Complex.ofReal_div,add_comm]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
