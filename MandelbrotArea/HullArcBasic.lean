module

public import MandelbrotArea.SquareHullMain
public import MandelbrotArea.SolidIntersections
public import MandelbrotArea.RescaleClusterCut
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
# The open part added by filling a comparison trace
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open Visits.Rescaling.Span
variable {A B K H D U V W : Set ℂ} {x y z : ℂ} {a b α β s : ℝ} {L : ℝ → ℂ}

/-- The points added by filling a compact trace. -/
@[expose] public def addedRegion (K : Set ℂ) :=
  Envelope.solid K \ K

/-- Retain the two ends and the other connecting set when a middle
subarc is cut out of a comparison. -/
@[expose] public def aroundArc (D : Set ℂ) (L : ℝ → ℂ) (a α β b : ℝ) :=
  D ∪ L '' Icc a α ∪ L '' Icc β b

public theorem addedRegion_open (k : IsCompact K) : IsOpen (addedRegion K) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x h
  have a : x ∈ interior (Envelope.solid K) := by
    by_contra e
    exact h.2 (Envelope.rim k.isClosed ⟨subset_closure h.1,e⟩)
  exact inter_mem (mem_interior_iff_mem_nhds.mp a) (k.isClosed.isOpen_compl.mem_nhds h.2)

public theorem solid_full (K : Set ℂ) :
    Envelope.solid (Envelope.solid K) ⊆ Envelope.solid K :=
  fun _ v F t R p w => v F t R p (fun _ x => x F t R p w)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
