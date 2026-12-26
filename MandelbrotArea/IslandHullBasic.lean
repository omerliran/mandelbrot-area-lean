module

public import MandelbrotArea.IslandLocalMain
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
# A relative neighborhood in the projected part of the hull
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
  {C : ℂ → ℂ} {D : Set ℂ}


/-- The projection of the part of the hull on one lifted component. -/
@[expose] public def projectedPart (P : ℂ → ℂ) (B : Set ℂ) (x : ℂ) (K : Set ℂ) :=
  P '' (Envelope.solid K ∩ islandAt P B x)

/-- All newly filled points on the component project to points
having a relative neighborhood in the compact image, even at the rim. -/
public theorem Projection.part_near (q : Projection U P) (o : IsOpen U)
    (d : ClosedChart C B) (k : IsCompact K)
    (i : z ∈ islandAt P B x) (f : z ∈ addedRegion K) :
    projectedPart P B x K ∈ 𝓝[B] (P z) := by
  have v : addedRegion K ∩ {w | P w ∈ B → w ∈ islandAt P B x} ∈ 𝓝 z :=
    inter_mem ((addedRegion_open k).mem_nhds f) ((q.islands o d).stable i)
  refine mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds
    (q.open_at o (islandAt_sub _ _ _ i).1 v)) self_mem_nhdsWithin) ?_
  rintro _ ⟨⟨w,h,rfl⟩,p⟩
  exact ⟨w,⟨h.1.1,h.2 p⟩,rfl⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
