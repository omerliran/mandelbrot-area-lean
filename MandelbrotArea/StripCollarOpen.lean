module

public import MandelbrotArea.StripCollarBasic
import MandelbrotArea.StripCollarWind
import Ray.Dynamics.Multiple
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Extending a disk projection across a lifted boundary arc
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {U : Set ℂ} {P C u : ℂ → ℂ} {R ε : ℝ} {x : ℂ}

/-- Inverting the lift near a boundary point gives an analytic extension
that agrees with the projection on the disk side. -/
public theorem EndLift.extension (l₀ : EndLift P C ε u) (d : Port U C R ε)
    (p₀ : Projection U P) (i : x ∈ axis) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f (u x) ∧ deriv f (u x) ≠ 0 ∧
      f (u x) = C (wind x) ∧ f =ᶠ[𝓝[disk] (u x)] P := by
  have a := l₀.regular x i
  have n := l₀.axis_deriv d p₀ i
  let v := a.hasStrictDerivAt.localInverse u (deriv u x) x n
  have b : AnalyticAt ℂ v (u x) := a.analyticAt_localInverse n
  have left : ∀ᶠ z in 𝓝 x, v (u z) = z := a.hasStrictDerivAt.eventually_left_inverse n
  have e := left.self_of_nhds
  have m : wind x ∈ ball 0 R := mem_ball_zero_iff.mpr ((wind_unit i).trans_lt d.large)
  have c := d.analytic _ m
  have reg : AnalyticAt ℂ (C ∘ wind) (v (u x)) := by
    rw [e]
    exact c.comp (wind_reg x)
  refine ⟨(C ∘ wind) ∘ v, reg.comp b, ?_, congrArg (C ∘ wind) e, ?_⟩
  · have dv : deriv v (u x) = (deriv u x)⁻¹ :=
      (a.hasStrictDerivAt.to_localInverse n).hasDerivAt.deriv
    rw [deriv_comp _ reg.differentiableAt b.differentiableAt, dv, e,
      deriv_comp _ c.differentiableAt (wind_reg x).differentiableAt]
    exact mul_ne_zero (mul_ne_zero (d.inj.deriv_ne_zero isOpen_ball m c) (wind_simple x))
      (inv_ne_zero n)
  · have touch := l₀.touch (V := {z | v (u z) = z}) i left
    filter_upwards [touch.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw j
    obtain ⟨z, ⟨l, k⟩, rfl⟩ := hw.1 j
    exact (congrArg (C ∘ wind) l).trans (l₀.over z k).symm

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
