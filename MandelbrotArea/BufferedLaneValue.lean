module

public import MandelbrotArea.BufferedLaneBasic

/-!
# Recovering physical points and identifying sheets at a single point
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {x p w z : ℂ} {n h : ℕ}
  {U T : Set ℂ} {P : ℂ → ℂ}

public theorem BufferedLane.patch_sub (d : BufferedLane A B x n U P h T) :
    d.patch ⊆ d.E.physical d.base := by
  rintro _ ⟨s, j, _, t, m, _, rfl⟩
  exact Passage.leaf_physical (d.data.sub j) j (Ioo_subset_Icc_self m)

public theorem BufferedLane.value (d : BufferedLane A B x n U P h T)
    (k : p ∈ d.patch) (e : d.G p = w) :
    w ∈ disk ∧ d.F w = p := by
  rw [← e]
  exact ⟨d.data.recovers.lift.into (d.patch_sub k), d.data.recovers.left (d.patch_sub k)⟩

public theorem BufferedLane.sheet_eq (d d' : BufferedLane A B x n U P h T)
    (m : Disjoint U (rawPost x n)) (k : z ∈ disk) (l : d.F z = d'.F z) :
    EqOn d.F d'.F disk := by
  have a := d.data.recovers.sheet
  have b := d'.data.recovers.sheet
  exact raw_unique (x := x) n (convex_ball (0 : ℂ) 1).isPreconnected
    a.analytic.continuousOn b.analytic.continuousOn
    (fun t u => (a.over t u).trans (b.over t u).symm)
    (fun _ u => b.clear d.data.layout.proj m u) k l

end MandelbrotArea.Periods.Renorm.Coverage.Surface
