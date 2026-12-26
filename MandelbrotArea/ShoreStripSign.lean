module

public import MandelbrotArea.ShoreStripBasic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The sign of the boundary derivative from vertical difference quotients
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {ε : ℝ} {f : ℂ → ℂ} {x : ℂ}

/-- At a real point with real image, the upper side condition forces
nonnegative horizontal derivative. -/
public theorem upper_sign (v : 0 < ε) (a : AnalyticAt ℂ f x) (i : x ∈ axis)
    (r : f x ∈ axis) (h : ∀ z ∈ band ε, 0 < (f z).im) :
    0 ≤ (deriv f x).re := by
  have vertical : Tendsto (fun t : ℝ ↦ Complex.I * t) (𝓝[>] 0) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.continuousWithinAt
        (x := 0) (s := Ioi 0)).tendsto.const_mul Complex.I
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ht))
  have slope := a.differentiableAt.hasDerivAt.tendsto_slope_zero.comp vertical
  apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp slope)
  filter_upwards [Ioo_mem_nhdsGT v] with t ht
  change x.im = 0 at i
  change (f x).im = 0 at r
  have inside : x + Complex.I * t ∈ band ε := by
    simpa [band, i] using ht
  simp only [Function.comp_apply, smul_eq_mul, ← div_eq_inv_mul, ← div_div,
    Complex.div_ofReal_re, Complex.div_I, Complex.neg_re, Complex.mul_I_re,
    neg_neg, Complex.sub_im, r, sub_zero]
  exact (div_pos (h _ inside) ht.1).le

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
