module

public import MandelbrotArea.IslandHullImage
public import MandelbrotArea.IslandHullSide
public import MandelbrotArea.IslandHullRecover
public import MandelbrotArea.IslandHullPrefix
public import MandelbrotArea.IslandHullOmit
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
# Excluding lifted components from newly filled regions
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


/-- If the trace touches this component only over the rim and a
point of the interior is omitted, no newly enclosed point can
belong to the component. The trace itself may still meet the rim. -/
public theorem Projection.island_miss (q : Projection U P) (o : IsOpen U)
    (d : ClosedChart C B) (i : a ∈ interior B) (n : a ∉ U)
    (k : IsCompact K) (b : K ⊆ disk)
    (e : ∀ z ∈ K, z ∈ islandAt P B x → P z ∉ interior B) :
    Disjoint (islandAt P B x) (addedRegion K) := by
  refine disjoint_left.mpr fun z j f => ?_
  have r : P z ∈ B := (islandAt_sub _ _ _ j).2
  obtain ⟨V,t,v,m⟩ := mem_nhdsWithin.mp (q.part_near o d k j f)
  obtain ⟨w,h,l⟩ := ((mem_closure_iff_frequently.mp
    (d.dense_inside r)).and_eventually (t.eventually_mem v)).exists
  exact disjoint_left.mp (q.part_excludes o d i n k b e) h (m ⟨l,interior_subset h⟩)

/-- A lifted component which misses the whole trace also misses
its filled hull. -/
public theorem Projection.island_outside (q : Projection U P) (o : IsOpen U)
    (d : ClosedChart C B) (i : a ∈ interior B) (n : a ∉ U)
    (k : IsCompact K) (b : K ⊆ disk) (e : Disjoint (islandAt P B x) K) :
    Disjoint (islandAt P B x) (Envelope.solid K) := by
  have m := q.island_miss o d i n k b (x := x)
    (fun _ h l => (disjoint_left.mp e l h).elim)
  exact disjoint_left.mpr fun _ j f =>
    disjoint_left.mp m j ⟨f,disjoint_left.mp e j⟩

/-- Near a contact on the starting island, all newly enclosed
points recover to the physical exterior of the initial layout. -/
public theorem RawSheet.added_side {Idx : Type} [Finite Idx] {S : Layout Idx}
    {t : Idx} (s : RawSheet y n P F) (q : Projection U P) (o : IsOpen U)
    (d : ClosedChart C B) (i : a ∈ interior B) (n₀ : a ∉ U)
    (k : IsCompact K) (b : K ⊆ disk)
    (e : ∀ w ∈ K, w ∈ islandAt P B x → P w ∉ interior B)
    (r : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (j : z ∈ islandAt P B x) (p : F z ∈ S.island t)
    (m : MapsTo (quad y)^[n] (S.island t) B) :
    ∀ᶠ w in 𝓝 z, w ∈ addedRegion K → w ∈ F ⁻¹' S.region := by
  have u := q.island_miss o d i n₀ k b e
  filter_upwards [s.near_side (q.islands o d) j (S.only_near r p) m] with w h v
  exact h fun l => disjoint_left.mp u l v

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
