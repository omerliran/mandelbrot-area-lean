module

public import MandelbrotArea.LiftedArcBasic

/-!
# Connectedness and compact closure of a lifted boundary arc
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {P g u : ℂ → ℂ} {ε : ℝ}

public theorem axis_connected : IsConnected axis := by
  have e : axis = range Complex.ofReal := by
    ext z
    constructor
    · intro h
      exact ⟨z.re, Complex.ext rfl (show z.im = 0 from h).symm⟩
    · rintro ⟨x, rfl⟩
      exact rfl
  rw [e]
  exact isConnected_range Complex.continuous_ofReal

public theorem Bank.connected (d : Bank ε u) : IsConnected (shore u) :=
  axis_connected.image u d.continuous

public theorem Bank.closure_bound (d : Bank ε u) : closure (shore u) ⊆ sphere 0 1 :=
  closure_minimal d.bound isClosed_sphere

public theorem Bank.compact (d : Bank ε u) : IsCompact (closure (shore u)) :=
  (isCompact_sphere _ _).of_isClosed_subset isClosed_closure d.closure_bound

public theorem ClosedDeck.shore_closure (d : ClosedDeck P g) (w : Bank ε u) :
    g '' closure (shore u) = closure (g '' shore u) := by
  have c : ContinuousOn g (closure (shore u)) :=
    d.regular.continuousOn.mono (w.closure_bound.trans sphere_subset_closedBall)
  exact Subset.antisymm c.image_closure
    (closure_minimal (image_mono subset_closure) (w.compact.image_of_continuousOn c).isClosed)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
