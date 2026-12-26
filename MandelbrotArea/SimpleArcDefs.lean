module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.ContinuousOn

/-!
# Joint logarithms along an exterior arc

The arc runs from its landing point at time zero to a point outside
the compact set at time one. The one vanishing pair is omitted.
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Fan
noncomputable section

@[expose] public def arcSet (H : Set ℂ) (a : ℂ) : Set (ℝ × ℂ) :=
  {p | p.1 ∈ Icc 0 1 ∧ p.2 ∈ H ∧ (p.1 ≠ 0 ∨ p.2 ≠ a)}

public structure ArcLog (H : Set ℂ) (a : ℂ) (γ : ℝ → ℂ) (B : ℝ × ℂ → ℂ) : Prop where
  cont : ContinuousOn B (arcSet H a)
  eq : ∀ p ∈ arcSet H a, Complex.exp (B p) = γ p.1 - p.2

end
end MandelbrotArea.Periods.Renorm.Coverage.Fan
