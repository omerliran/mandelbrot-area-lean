module

public import MandelbrotArea.StripWindingBasic

/-!
# Analyticity and derivative of a continuous logarithm
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {V : Set ℂ} {f Lₛ : ℂ → ℂ} {z : ℂ}

public theorem LogOf.reg (h : LogOf V f Lₛ) (o : IsOpen V) (a : AnalyticAt ℂ f z)
    (i : z ∈ V) : AnalyticAt ℂ Lₛ z := by
  have e : AnalyticAt ℂ Complex.exp (Lₛ z) := analyticAt_cexp
  have n : deriv Complex.exp (Lₛ z) ≠ 0 := by
    rw [Complex.deriv_exp]
    exact Complex.exp_ne_zero _
  have c := h.cont.continuousAt (o.mem_nhds i)
  apply ((e.analyticAt_localInverse n).comp_of_eq a (h.value z i).symm).congr
  filter_upwards [o.mem_nhds i, c.eventually (e.hasStrictDerivAt.eventually_left_inverse n)]
    with w j l
  rw [comp_apply, ← h.value w j]
  exact l

public theorem LogOf.deriv_eq (h : LogOf V f Lₛ) (o : IsOpen V) (a : AnalyticAt ℂ f z)
    (i : z ∈ V) : deriv Lₛ z = deriv f z / f z := by
  have e : f =ᶠ[𝓝 z] fun w => Complex.exp (Lₛ w) := by
    filter_upwards [o.mem_nhds i] with w j using (h.value w j).symm
  have d := ((h.reg o a i).differentiableAt.hasDerivAt.cexp.congr_of_eventuallyEq e).deriv
  rw [d, h.value z i, mul_comm, mul_div_cancel_right₀]
  rw [← h.value z i]
  exact Complex.exp_ne_zero _

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
