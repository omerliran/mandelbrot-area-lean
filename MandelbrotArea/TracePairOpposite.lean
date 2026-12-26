module

public import MandelbrotArea.TracePairBasic

/-!
# Opposite traces cannot enclose a common prefix point
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Y Z T W W' K K' X X' : Set ℂ} {z : ℂ}

public theorem TraceWitness.crossing (c : TraceWitness Y T W K X z)
    (d : TraceWitness Z T W' K' X' z)
    (a : Disjoint Y (Envelope.solid K')) (b : Disjoint Z (Envelope.solid K))
    (l : Disjoint Y W') (m : Disjoint W W') : False := by
  have clear := d.flanks K c.compact.isClosed (c.other m.symm d.before l.symm) b
  have off : Disjoint X K' := by
    refine disjoint_left.mpr fun w x e ↦ ?_
    rcases c.enters x with y | k
    · exact disjoint_left.mp a y (Envelope.subset K' e)
    rcases d.covers e with (u | t) | v
    · exact disjoint_left.mp clear u k
    · exact disjoint_left.mp c.avoids x t
    · exact disjoint_left.mp b v k
  obtain ⟨w, x, y⟩ := c.origin
  have out := outside_of_connected d.compact.isClosed c.connected off x (disjoint_left.mp a y)
  exact disjoint_left.mp out c.point d.enclosed

end MandelbrotArea.Periods.Renorm.Coverage.Surface
