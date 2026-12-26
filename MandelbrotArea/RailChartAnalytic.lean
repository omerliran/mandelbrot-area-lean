module

public import MandelbrotArea.RailChartBasic

/-!
# The recovered lift is analytic on each open strip of retained bases
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {J K : Set ℝ} {Idx : Type} {A B : Layout Idx} {E : Passage A}
  {G P F : ℂ → ℂ} {Y D : Set ℂ} {n : ℕ} {x₀ : ℂ} {i : Idx}

public theorem LiftedLane.rail_chart (l : LiftedLane E B x₀ n D P G F J i Y)
    (o : IsOpen K) (k : K ⊆ J) : RailChart K (G ∘ E.start.chart) := by
  refine ⟨o, ?_, l.recovers.rowBand_inj l.sub k⟩
  have reg : AnalyticOnNhd ℂ E.start.chart (rowBand K) :=
    fun z h ↦ E.start.reg z h.1
  have into : MapsTo E.start.chart (rowBand K) (E.physical J) :=
    fun _ h ↦ mem_image_of_mem _ (Passage.rowBand_sub l.sub k h)
  exact (l.recovers.lift.pre reg.continuousOn into).analytic l.layout.proj l.layout.domain
    (rowBand_open o) (fun z h ↦ (iterate_entire x₀ n _ (mem_univ _)).comp (reg z h))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
