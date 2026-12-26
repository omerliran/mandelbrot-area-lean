module

public import MandelbrotArea.RailLiftCommon
public import MandelbrotArea.RailLiftExtend
public import MandelbrotArea.RailLiftJoin
public import MandelbrotArea.RailLiftRecover
public import MandelbrotArea.RailLiftPaths
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The lifted endpoints belong to one component over the terminal island
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {A B W K U V T Y : Set ℂ} {P F G H g : ℂ → ℂ} {n : ℕ}
  {γ η : C(I,ℂ)} {a b z w x y : ℂ} {R : ℝ}

/-- The given lane lift extends over the *same* terminal connector,
and the analytic inverse that serves the lane also recovers every
point of this connector. -/
public theorem RailPair.recover_roof (r : RailPair A B γ η)
    (d : Recovered x n P Y G F) (s : lowerTrace A γ η ⊆ Y)
    (q : Projection (punctured (rawPost x n) R) P)
    (p : 0 < R) (b : rawPost x n ⊆ ball 0 R)
    (u : MapsTo (quad x)^[n] (railSet A B γ η) (closedBall 0 R))
    (e : Envelope.Avoid (railSet A B γ η) (rawBad x n))
    (j : IsPreconnected A) (k : IsPreconnected B) :
    ∃ H, Recovered x n P (railSet A B γ η) H F ∧ EqOn H G (lowerTrace A γ η) := by
  have i := r.lower_connected j
  obtain ⟨H,l,h⟩ := q.extend_lift p (rawPost_finite _ _) b (raw_cont x n) u e i
    (lower_sub A B γ η) (d.lift.mono s)
  obtain ⟨z,t⟩ := i.nonempty
  exact ⟨H,d.extend q (disjoint_left.mpr fun _ g => g.2) l
    (r.trace_connected j k).isPreconnected (s t) (lower_sub _ _ _ _ t) (h t),h⟩

/-- Both terminal lifts belong to the same path component above the
target disk. It suffices that the physical connector projects there. -/
public theorem RailPair.same_island (r : RailPair A B γ η)
    (d : Recovered x n P Y G F) (s : lowerTrace A γ η ⊆ Y)
    (q : Projection (punctured (rawPost x n) R) P)
    (p : 0 < R) (b : rawPost x n ⊆ ball 0 R)
    (u : MapsTo (quad x)^[n] (railSet A B γ η) (closedBall 0 R))
    (e : Envelope.Avoid (railSet A B γ η) (rawBad x n))
    (j : IsPreconnected A) (k : IsPathConnected B)
    (m : MapsTo (quad x)^[n] B W) :
    islandAt P W (G (γ 1)) = islandAt P W (G (η 1)) := by
  obtain ⟨H,c,h⟩ := r.recover_roof d s q p b u e j k.isConnected.isPreconnected
  have y := lower_ends A γ η
  rw [← h y.1,← h y.2]
  exact (c.lift.terminals (roof_sub _ _ _ _) m k r.left.finish r.right.finish).2

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
