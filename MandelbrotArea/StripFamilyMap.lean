module

public import MandelbrotArea.StripFamilyBasic

/-!
# Restricting physical sheets to the ordinary strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx ι : Type} {B : Layout Idx} {x : ℂ} {n : ℕ}
  {F : ℂ → ℂ} {Φ : ι → ℂ → ℂ}

public theorem PhysicalSheet.over_strip (d : PhysicalSheet B (quad x)^[n] F)
    (m₀ : Disjoint B.region (rawPost x n)) (i : Idx) :
    OverStrip B i x n (F ∘ (B.side i).lift) := by
  refine ⟨d.strip_map m₀ i, ?_⟩
  intro z hz
  exact (d.over _ ((B.side i).into hz)).trans ((B.side i).cover hz).symm

public theorem SheetIndex.over_strip (d : SheetIndex B x n Φ)
    (m₀ : Disjoint B.region (rawPost x n)) (i : Idx) (j : ι) :
    OverStrip B i x n (Φ j ∘ (B.side i).lift) := by
  have sheet : PhysicalSheet B (quad x)^[n] (Φ j) :=
    ⟨(d.sheet j).analytic.continuousOn, (d.sheet j).over⟩
  exact sheet.over_strip m₀ i

end MandelbrotArea.Periods.Renorm.Coverage.Surface
