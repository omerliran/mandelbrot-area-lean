module

public import MandelbrotArea.RailSelectionBasic

/-!
# Injectivity of the lifted chart on a retained strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {J K : Set ℝ} {Idx : Type} {A : Layout Idx} {E : Passage A}
  {G P F : ℂ → ℂ}

public theorem Passage.rowBand_sub (j : J ⊆ E.baseInterval) (p : K ⊆ J) :
    rowBand K ⊆ E.retained J :=
  fun _ h => ⟨⟨⟨h.1.1.le, h.1.2.le⟩, j (p h.2)⟩, .inr (p h.2)⟩

public theorem Recovered.rowBand_inj {n : ℕ} {x : ℂ}
    (d : Recovered x n P (E.physical J) G F) (j : J ⊆ E.baseInterval) (p : K ⊆ J) :
    InjOn (G ∘ E.start.chart) (rowBand K) := by
  have sub := Passage.rowBand_sub j p
  exact d.inj.comp (E.box_inj.mono (sub.trans (E.retained_sub J)))
    (fun _ h => mem_image_of_mem _ (sub h))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
