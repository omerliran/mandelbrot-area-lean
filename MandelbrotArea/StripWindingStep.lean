module

public import MandelbrotArea.StripWindingBasic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Periodicity of the derivatives in the two strip coordinates
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U : Set ℂ} {P C u g : ℂ → ℂ} {ε k : ℝ} {L₀ R₀ z : ℂ}

public theorem Circuit.strip_step (d : Circuit P u ε L₀ R₀ k g) (p₀ : Projection U P)
    (i : z ∈ band 1) : deriv (projectStrip P L₀ R₀) (z + (stride k:ℂ)) =
      deriv (projectStrip P L₀ R₀) z := by
  have e : (fun w ↦ projectStrip P L₀ R₀ (w + (stride k:ℂ))) =ᶠ[𝓝 z]
      projectStrip P L₀ R₀ := by
    filter_upwards [(band_open 1).mem_nhds i] with w j using d.project_step p₀ j
  simpa only [deriv_comp_add_const] using e.deriv_eq

public theorem Circuit.adjust_step (d : Circuit P u ε L₀ R₀ k g) (h : EndLift P C ε u)
    (i : z ∈ band ε) : deriv (adjust L₀ R₀ u) (z+1) = deriv (adjust L₀ R₀ u) z := by
  have e : (fun w ↦ adjust L₀ R₀ u (w+1)) =ᶠ[𝓝 z]
      (fun w ↦ adjust L₀ R₀ u w + (stride k:ℂ)) := by
    filter_upwards [(band_open ε).mem_nhds i] with w j using d.upper_step h.toBank j
  simpa only [deriv_comp_add_const,deriv_add_const] using e.deriv_eq

end MandelbrotArea.Periods.Renorm.Coverage.Surface
