module

public import MandelbrotArea.ShoreStripBasic
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Monotonicity of the real part along the base line
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {f : ℂ → ℂ}

public theorem monotone_base (a : ∀ z ∈ axis, AnalyticAt ℂ f z)
    (d : ∀ z ∈ axis, 0 ≤ (deriv f z).re) :
    Monotone (fun x : ℝ => (f x).re) := by
  have h (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (f y).re) (deriv f x).re x :=
    (a x (Complex.ofReal_im x)).differentiableAt.hasDerivAt.real_of_complex
  apply monotone_of_deriv_nonneg (fun x ↦ (h x).differentiableAt)
  intro x
  rw [(h x).deriv]
  exact d x (Complex.ofReal_im x)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
