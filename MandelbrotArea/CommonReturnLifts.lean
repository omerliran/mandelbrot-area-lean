module

public import MandelbrotArea.CommonReturnBasic
import MandelbrotArea.RestrictedStability

/-!
# Lifts outside a compact invariant subset of a limit model

The quadratic-like lift estimate uses only the source and target of
the restriction. It applies to the limiting germ without any continuity
hypothesis on the rest of the plane.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {E V A : Set ℂ} {y : ℂ} {f : ℂ → ℂ}

/-- The inverse lifts have a common modulus of continuity at y, independent
of the number of steps and of the chosen prehistory in the filled set. -/
public theorem Model.lifts (h : Model f E V) (k : IsCompact A) (_sub : A ⊆ filled f E)
    (v : f 0 ∈ A) (m : MapsTo f A A)
    (s : y ∈ filled f E) (e : y ∉ A) : Envelope.Lifts f (filled f E) y := by
  -- The general estimate works for any closed invariant obstacle.
  exact Envelope.lifts h.quad k.isClosed v m s e

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
