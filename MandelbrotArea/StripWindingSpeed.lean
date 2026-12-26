module

public import MandelbrotArea.StripWindingBasic

/-!
# Comparing the strip and physical chart derivatives
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U : Set ℂ} {P C u g : ℂ → ℂ} {R ε k : ℝ} {L₀ R₀ z : ℂ}

public theorem Circuit.speed (d : Circuit P u ε L₀ R₀ k g)
    (p₀ : Projection U P) (a : Port U C R ε) (h : EndLift P C ε u) (i : z ∈ band ε) :
    deriv (projectStrip P L₀ R₀) (adjust L₀ R₀ u z) * deriv (adjust L₀ R₀ u) z =
      deriv C (wind z) * (wind z * turnRate) := by
  have e : projectStrip P L₀ R₀ ∘ adjust L₀ R₀ u =ᶠ[𝓝 z] C ∘ wind := by
    filter_upwards [(band_open ε).mem_nhds i] with w j using d.project_adjust p₀ h j
  have t := e.deriv_eq
  rw [deriv_comp z (d.ordered.project_reg p₀ _ (d.adjust_in h.toBank i)).differentiableAt
      (d.adjust_reg h _ i).differentiableAt,
    deriv_comp z (a.analytic _ (a.wind_mem i)).differentiableAt (wind_reg z).differentiableAt,
    deriv_wind] at t
  exact t

end MandelbrotArea.Periods.Renorm.Coverage.Surface
