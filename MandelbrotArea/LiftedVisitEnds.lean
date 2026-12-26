module

public import MandelbrotArea.LiftedVisitBasic

/-!
# Initial and terminal islands of a closed lifted prefix
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G : ℂ → ℂ} {U T Z Y : Set ℂ} {x : ℂ} {n : ℕ} {i : Idx} {s t : ℝ}

public theorem LiftedLane.start_met (d : LiftedLane E B x n U P G F J i Y)
    (j : s ∈ J) (t₀ : 0 ≤ t) : Y ∈ E.met B P G s t :=
  ⟨d.start.lifted,0,left_mem_Icc.mpr t₀,d.start.feet (d.sub j)⟩

public theorem FirstOn.end_met (h : FirstOn E G J T s t) (l : T ∈ B.lifted P) :
    T ∈ E.met B P G s t :=
  ⟨l,t,right_mem_Icc.mpr h.time.1.le,h.stop⟩

public theorem LiftedLane.only_start (d : LiftedLane E B x n U P G F J i Y)
    (j : s ∈ J) (e : Z ∈ B.lifted P) (z₀ : E.foot G s ∈ Z) : Z = Y := by
  by_contra h
  exact disjoint_left.mp (d.layout.disjoint e d.start.lifted h) z₀ (d.start.feet (d.sub j))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
