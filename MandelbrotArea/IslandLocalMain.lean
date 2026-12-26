module

public import MandelbrotArea.IslandLocalPatch
public import MandelbrotArea.IslandLocalSheet
public import MandelbrotArea.IslandLocalClosed
public import MandelbrotArea.IslandLocalDisk
public import MandelbrotArea.IslandLocalHull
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
# Relative openness of every lifted component up to the rim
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

/-- At every lifted point, including a point above the rim, all
sufficiently near lifts above this closed disk are joined to it. -/
public theorem Projection.islands (q : Projection U P) (o : IsOpen U)
    (d : ClosedChart C B) : LocalIslands P B := by
  intro z i
  obtain ⟨V,e,j,G,g,k⟩ := q.around o i.1
  obtain ⟨T,t,l,m⟩ := d.path_patch i.2 (e.mem_nhds j)
  have a : T ⊆ V := fun _ h => (m h).2
  have b : MapsTo G T (overIsland P B) := by
    intro w v
    exact ⟨g.into (a v),by rw [mem_preimage,g.right _ (a v)]; exact (m v).1⟩
  have r : Tendsto P (𝓝[overIsland P B] z) (𝓝[B] (P z)) :=
    (q.analytic _ i.1).continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun _ h => h.2)
  have v : G '' V ∈ 𝓝 z := (g.open_sheet e).mem_nhds ⟨_,j,k⟩
  have y := mem_of_mem_nhdsWithin (show P z ∈ B from i.2) t
  filter_upwards [r t,mem_nhdsWithin_of_mem_nhds v] with w h u
  have H := ((l.joinedIn _ y (P w) h).map (g.analytic.continuousOn.mono a)).mono b.image_subset
  rw [k,g.left_on u] at H
  exact H

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
