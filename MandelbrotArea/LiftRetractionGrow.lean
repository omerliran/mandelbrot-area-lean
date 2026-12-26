module

public import MandelbrotArea.LiftRetractionBasic

/-!
# Enlarging a chart without admitting new punctures
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {C : ℂ → ℂ} {V B : Set ℂ} {R : ℝ}

public theorem ClosedChart.grown (d : ClosedChart C B)
    (k : V.Finite) (s : B ⊆ ball (0:ℂ) R) (e : V ∩ B ⊆ interior B) :
    ∃ r, Grown C B V R r := by
  have o : IsOpen (ball (0 : ℂ) R \ (V \ B)) :=
    isOpen_ball.sdiff (k.subset sdiff_subset).isClosed
  obtain ⟨r, p, reg, inj, into⟩ := d.grow o (fun _ h => ⟨s h, fun m => m.2 h⟩)
  refine ⟨r, d, p, reg, inj, fun _ h => (into h).1, ?_⟩
  intro z hz v
  have b : C z ∈ B := by
    by_contra n
    exact (into hz).2 ⟨v, n⟩
  obtain ⟨w, hw, eq⟩ := d.inside.ge (e ⟨v, b⟩)
  exact (inj (ball_subset_ball p.le hw) hz eq) ▸ hw

end MandelbrotArea.Periods.Renorm.Coverage.Surface
