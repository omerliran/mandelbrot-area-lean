module

public import MandelbrotArea.FirstArrivalMain
public import MandelbrotArea.SimpleRotation
public import MandelbrotArea.SolidRoots
public import MandelbrotArea.SimpleSeparate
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
# Square roots on a compact planar trace
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open Visits.Rescaling.Span
variable {K H A B S T U X Y : Set ℂ} {a z w : ℂ} {f g : ℂ → ℂ}

/-- A single-valued square root on a compact trace, without any
choice of parametrization for the trace. -/
@[expose] public def RootOn (a : ℂ) (K : Set ℂ) : Prop :=
  ∃ f : ℂ → ℂ, ContinuousOn f K ∧ ∀ z ∈ K, f z ^ 2 = z - a

public theorem RootOn.mono (h : RootOn a K) (s : T ⊆ K) : RootOn a T := by
  obtain ⟨f,c,q⟩ := h
  exact ⟨f,c.mono s,fun z e => q z (s e)⟩

/-- The part of the quadratic preimage containing the critical point. -/
@[expose] public def rootPart (a : ℂ) (H : Set ℂ) :=
  connectedComponentIn ((quad a) ⁻¹' H) 0

public theorem rootPart_subset (a : ℂ) (H : Set ℂ) :
    rootPart a H ⊆ (quad a) ⁻¹' H := connectedComponentIn_subset _ _

public theorem rootPart_zero (h : a ∈ H) : 0 ∈ rootPart a H :=
  mem_connectedComponentIn (by simpa [quad] using h)

public theorem rootPart_con (a : ℂ) (H : Set ℂ) : IsPreconnected (rootPart a H) :=
  isPreconnected_connectedComponentIn

public theorem rootPart_neg (h : a ∈ H) :
    MapsTo Neg.neg (rootPart a H) (rootPart a H) := by
  refine mapsTo_iff_image_subset.mpr (((rootPart_con a H).image _
    continuous_neg.continuousOn).subset_connectedComponentIn ?_ ?_)
  · exact ⟨0,rootPart_zero h,neg_zero⟩
  · rintro _ ⟨y,q,rfl⟩
    simpa [quad] using (rootPart_subset a H q)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
