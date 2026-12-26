module

public import MandelbrotArea.CoreCutoffBasic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Thresholds for a cutoff in the logarithmic density
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U T : Set ℂ} {P : ℂ → ℂ}

/-- A lower bound on the image works even when the compact set is empty. -/
public theorem Projection.floor_on (p₀ : Projection U P) (o : IsOpen U) (c : IsCompact T)
    (i : T ⊆ U) : ∃ s : ℝ, ∀ z ∈ T, 1 < logDensity P z - s := by
  have a : ContinuousOn (logDensity P) T :=
    fun _ j ↦ (p₀.smooth_log o (i j)).continuousAt.continuousWithinAt
  obtain ⟨r,b⟩ := c.bddBelow_image a
  refine ⟨r - 2, fun z j ↦ ?_⟩
  have l : r ≤ logDensity P z := b (mem_image_of_mem _ j)
  linarith only [l]

/-- Beyond a sufficiently large radius the shifted log density is negative. -/
public theorem Projection.below (p₀ : Projection U P) (o : IsOpen U) (h : IsCompact Uᶜ)
    (s : ℝ) : ∃ R > 0, ∀ z : ℂ, R ≤ ‖z‖ → z ∈ U ∧ logDensity P z - s < 0 := by
  obtain ⟨R,b,d⟩ := p₀.small o h s
  refine ⟨R,b,fun z j ↦ ?_⟩
  obtain ⟨i,l⟩ := d z j
  exact ⟨i,sub_neg.mpr ((Real.log_lt_iff_lt_exp (p₀.positive o i)).mpr l)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
