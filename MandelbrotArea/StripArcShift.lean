module

public import MandelbrotArea.StripArcBasic

/-!
# Integer translations of a strip arc preserve its projection and end heights
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {i : Idx} {φ : I → ℂ}
  {Q : ℂ → ℂ} {η : C(I,ℂ)}

public theorem StripArc.shift (h : StripArc S i Q η φ) (k : ℤ) :
    StripArc S i Q η (shiftArc φ k (S.width i)) := by
  refine ⟨h.cont.add continuousOn_const,fun _ m => band_translate (h.into m) k _,?_,?_⟩
  · intro t m
    exact ((S.turn i).project_int S.cover (h.into m) k).trans (h.projects m)
  · intro δ p
    exact (h.finish δ p).mono fun _ m => band_translate m k _

public theorem LowDeparture.shift (h : LowDeparture φ) (k : ℤ) (p : ℝ) :
    LowDeparture (shiftArc φ k p) :=
  fun δ e => (h δ e).mono fun _ m => band_translate m k p

public theorem HighDeparture.shift (h : HighDeparture φ) (k : ℤ) (p : ℝ) :
    HighDeparture (shiftArc φ k p) := by
  intro δ e
  filter_upwards [h δ e] with t m
  simpa [shiftArc] using m

end MandelbrotArea.Periods.Renorm.Coverage.Surface
