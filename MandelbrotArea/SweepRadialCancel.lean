module

public import MandelbrotArea.SweepRadialBasic

/-!
# Recovering the direction of a spoke after positive scaling
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {u : I} {y e : ℂ} {r : ℝ}

public theorem spoke_cancel (a : r ∈ Ioc (0 : ℝ) 1) (h : ‖e‖ = 1)
    (p : (r : ℂ) * y = (u.val : ℂ) * e) :
    y = (‖y‖ : ℂ) * e := by
  have eq := congrArg norm p
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg a.1.le,
    Real.norm_of_nonneg u.property.1,h,mul_one] at eq
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr a.1.ne')
  rw [p,← mul_assoc,← Complex.ofReal_mul,eq]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
