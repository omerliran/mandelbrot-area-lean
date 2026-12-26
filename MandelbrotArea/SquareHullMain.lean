module

public import MandelbrotArea.SquareHullAvoid
public import MandelbrotArea.SquareHullCompact
public import MandelbrotArea.SquareHullFrontier
public import MandelbrotArea.SquareHullSign
public import MandelbrotArea.SquareHullSplit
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
# One square-root test per unvisited disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open Visits.Rescaling.Span
variable {K H A B S T U X Y : Set ℂ} {a z w : ℂ} {f g : ℂ → ℂ}

/-- If K carries a continuous square root of z-a, it does not enclose a.
A continuous choice on the trace is important for this implication. -/
public theorem RootOn.outside (r : RootOn a K) (k : IsCompact K) (n : a ∉ K) :
    a ∉ Envelope.solid K := by
  intro h
  let X := rootPart a (Envelope.solid K)
  have c : IsCompact X := rootPart_compact a (Envelope.compact k)
  have t : (0 : ℂ) ∈ X := rootPart_zero h
  have v : IsConnected (frontier (Envelope.solid X)) :=
    ⟨nonempty_frontier_iff.mpr ⟨⟨0,Envelope.subset X t⟩,(Envelope.compact c).ne_univ⟩,
      ClusterPath.shell c (rootPart_con _ _)⟩
  exact no_even_section v (negative_shell (rootPart_neg h))
    (fun _ h => Envelope.rim k.isClosed (rootPart_frontier c.isClosed h)) n r

/-- It suffices to separate one point in each connected unvisited set.
Other exceptional points may be tested directly. -/
public theorem roots_avoid (k : IsCompact K) (s : A.Finite) (n : Disjoint K A)
    (u : ∀ a ∈ A, RootOn a K ∨ ∃ Y, IsPreconnected Y ∧ Disjoint Y K ∧ a ∈ Y ∧
      ∃ z ∈ Y, RootOn z K) :
    Envelope.Avoid K A := by
  have d : Disjoint (Envelope.solid K) A := by
    refine disjoint_left.mpr fun x h g => ?_
    rcases u x g with r|⟨Y,c,v,y,z,t,r⟩
    · exact r.outside k (fun f => disjoint_left.mp n f g) h
    · have s := r.outside k (disjoint_left.mp v t)
      exact disjoint_left.mp (outside_of_connected k.isClosed c v t s) y h
  have j : Envelope.solid (Envelope.solid K) ⊆ Envelope.solid K :=
    fun _ v F t R p w => v F t R p (fun _ x => x F t R p w)
  obtain ⟨f,a,i,q,e⟩ := Envelope.avoid (Envelope.compact k) j s d
  exact ⟨f,a,fun x h => i x (Envelope.subset _ h),q,e⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
