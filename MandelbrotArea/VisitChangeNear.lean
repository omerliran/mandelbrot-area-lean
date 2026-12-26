module

public import MandelbrotArea.VisitChangeBasic

/-!
# Nearby contacts stay on the same lifted component
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {P : ℂ → ℂ} {U Y : Set ℂ} {z : ℂ}

public theorem PuncturedLayout.alone [Finite Idx] (q₀ : PuncturedLayout B U P)
    (y₀ : Y ∈ B.lifted P) (l : z ∈ Y) :
    ∀ᶠ w in 𝓝 z, P w ∉ B.region → w ∈ Y := by
  obtain ⟨i, x, _, rfl⟩ := y₀
  have h := islandAt_sub _ _ _ l
  have c := (q₀.proj.analytic z h.1).continuousAt
  have loc := q₀.proj.islands q₀.domain (B.closedChart i)
  filter_upwards [c.tendsto.eventually (B.only_near q₀.apart h.2), loc.stable l]
    with w hw sw
  exact fun j => sw (hw j)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
