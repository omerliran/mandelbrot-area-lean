module

public import MandelbrotArea.RailLiftBasic

/-!
# Extending a lift from a connected part of a comparison trace
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {K V Y : Set ℂ} {P G g : ℂ → ℂ} {R : ℝ}

public theorem Projection.extend_lift (q : Projection (punctured V R) P)
    (p : 0 < R) (k : V.Finite) (b : V ⊆ ball 0 R)
    (c : Continuous g) (u : MapsTo g K (closedBall 0 R))
    (d : Envelope.Avoid K (g ⁻¹' V)) (j : IsConnected Y) (s : Y ⊆ K)
    (l : LiftsOn P Y g G) : ∃ H, LiftsOn P K g H ∧ EqOn H G Y := by
  obtain ⟨x, hx⟩ := j.1
  obtain ⟨H, h, e⟩ := q.on_trace p k b c u d (s hx) (l.into hx) (l.proj x hx)
  exact ⟨H, h, (h.mono s).unique l q (punctured_open _ _ k) j.2 hx e⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
