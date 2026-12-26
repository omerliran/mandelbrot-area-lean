module

public import MandelbrotArea.StripTraceBasic

/-!
# Regular physical charts on an open strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {G : ℂ → ℂ}

public theorem Side.physical_regular (X : Side S) (a : AnalyticOnNhd ℂ G disk)
    (e : ∀ z ∈ disk, deriv G z ≠ 0) :
    AnalyticOnNhd ℂ (G ∘ X.lift) (band 1) ∧ ∀ z ∈ band 1, deriv (G ∘ X.lift) z ≠ 0 := by
  have l : AnalyticOnNhd ℂ X.lift (band 1) := X.orient.unchannel_reg
  refine ⟨a.comp l X.into,?_⟩
  intro z m
  rw [deriv_comp z (a _ (X.into m)).differentiableAt (l z m).differentiableAt]
  refine mul_ne_zero (e _ (X.into m)) ?_
  intro h
  have d : diskDensity (X.lift z) * ‖deriv X.lift z‖ = bandDensity z :=
    X.orient.chart_metric m
  rw [h,norm_zero,mul_zero] at d
  exact (bandDensity_pos m).ne d

end MandelbrotArea.Periods.Renorm.Coverage.Surface
