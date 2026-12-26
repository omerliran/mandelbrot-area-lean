module

public import MandelbrotArea.ShoreAxisBasic

/-!
# Endpoint invariance and freedom of the shift on the open arc
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {U : Set ℂ} {b : ℂ} {l r R ε : ℝ} {P C g u : ℂ → ℂ}

public theorem ClosedDeck.pair_image (d : Segment b (shore u) l r) (a : Bank ε u)
    (w : ClosedDeck P g) (e : g '' shore u = shore u) :
    g '' {arcPoint b l,arcPoint b r} = {arcPoint b l,arcPoint b r} := by
  have inj : InjOn g (closure (shore u)) :=
    w.closed.injOn.mono (a.closure_bound.trans sphere_subset_closedBall)
  rw [← d.ends, inj.image_sdiff_subset subset_closure, w.shore_closure a, e]

public theorem EndLift.free_axis (a : EndLift P C ε u) (k : Port U C R ε)
    (p : Projection U P) (w : ∀ z ∈ axis, g (u z) = u (z + 1)) :
    ∀ z ∈ shore u, g z ≠ z := by
  rintro _ ⟨z, i, rfl⟩ h
  have j : z + 1 ∈ axis := by simpa [axis] using i
  have e := a.axis_inj k p j i ((w z i).symm.trans h)
  simp at e

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
