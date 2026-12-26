module

public import MandelbrotArea.SquareHullBasic

/-!
# Sign symmetry of the outer boundary
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open Visits.Rescaling.Span

variable {X : Set ℂ}

public theorem negative_shell (h : MapsTo Neg.neg X X) :
    MapsTo Neg.neg (frontier (Envelope.solid X)) (frontier (Envelope.solid X)) := by
  have f : Differentiable ℂ (Neg.neg : ℂ → ℂ) := differentiable_id.neg
  have m := Envelope.image f h
  have eq : Neg.neg ⁻¹' Envelope.solid X = Envelope.solid X := by
    refine Subset.antisymm (fun z hz => ?_) m
    simpa only [neg_neg] using m (show -z ∈ Envelope.solid X from hz)
  have s := f.continuous.frontier_preimage_subset (Envelope.solid X)
  rw [eq] at s
  exact s

end MandelbrotArea.Periods.Renorm.Coverage.Surface
