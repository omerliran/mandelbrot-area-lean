module

public import MandelbrotArea.StripBarrierBasic
import Mathlib.Analysis.Complex.AbsMax

/-!
# An interior maximum of the imaginary part on a strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {f : ℂ → ℂ} {z : ℂ}

/-- Exponentiation after a quarter turn sends an imaginary-part maximum
to a maximum of the modulus on the same strip. -/
public theorem band_max_im (d : AnalyticOnNhd ℂ f (band 1)) (h : z ∈ band 1)
    (m : ∀ w ∈ band 1, (f w).im ≤ (f z).im) : ∀ w ∈ band 1, (f w).im = (f z).im := by
  let g : ℂ → ℂ := fun w => Complex.exp (-Complex.I * f w)
  have a : AnalyticOnNhd ℂ g (band 1) :=
    fun w hw => (analyticAt_const.mul (d w hw)).cexp
  have e (w : ℂ) : ‖g w‖ = Real.exp (f w).im := by
    simp [g, Complex.norm_exp, Complex.mul_re]
  have b : IsMaxOn (norm ∘ g) (band 1) z := by
    intro w hw
    change ‖g w‖ ≤ ‖g z‖
    rw [e, e, Real.exp_le_exp]
    exact m w hw
  intro w hw
  have k : ‖g w‖ = ‖g z‖ := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (band_convex 1).isPreconnected (band_open 1) a.differentiableOn h b hw
  rw [e, e] at k
  exact Real.exp_injective k

end MandelbrotArea.Periods.Renorm.Coverage.Surface
