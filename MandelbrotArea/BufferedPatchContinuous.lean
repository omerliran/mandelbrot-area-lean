module

public import MandelbrotArea.BufferedPatchBasic
import Mathlib.Tactic.FunProp

/-!
# Continuity of the lifted closed prefixes
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {P : ℂ → ℂ} {U T : Set ℂ}
  {x z : ℂ} {n h : ℕ}

private theorem prefix_height (p : z ∈ band 1) (u : I) :
    u.val * z.im ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg u.property.1 p.1.le, (mul_le_of_le_one_left p.1.le u.property.2).trans p.2.le⟩

public theorem BufferedLane.prefix_cont (d : BufferedLane A B x n U P h T) :
    ContinuousOn ((d.G ∘ d.E.start.chart) ∘ railPrefix) (rowBand d.base ×ˢ (Set.univ : Set I)) := by
  have c : Continuous railPrefix := by
    unfold railPrefix
    rw [xy_eq]
    fun_prop
  refine d.data.recovers.box_cont.comp c.continuousOn ?_
  rintro ⟨z,u⟩ ⟨p,_⟩
  exact Passage.retained_leaf (d.data.sub p.2) p.2 (prefix_height p.1 u)

public theorem BufferedLane.prefix_into (d : BufferedLane A B x n U P h T)
    (p₀ : z ∈ rowBand d.base) (u₀ : I) : (d.G ∘ d.E.start.chart) (railPrefix (z,u₀)) ∈ disk :=
  d.data.recovers.rise_into (d.data.sub p₀.2) p₀.2 (prefix_height p₀.1 u₀)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
