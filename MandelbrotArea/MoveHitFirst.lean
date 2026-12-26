module

public import MandelbrotArea.MoveHitBasic

/-!
# First contact times under a deck transformation
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G Q : ℂ → ℂ} {U T Y : Set ℂ} {x : ℂ} {n : ℕ} {i : Idx} {s t : ℝ}

public theorem LiftedLane.first_move (l : LiftedLane E B x n U P G F J i Y)
    (d : Deck P Q) (k : T ∈ B.lifted P) :
    FirstOn E (Q ∘ G) J (Q '' T) s t ↔ FirstOn E G J T s t := by
  have hit (j : s ∈ J) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
      E.rise (Q ∘ G) s r ∈ Q '' T ↔ E.rise G s r ∈ T :=
    d.mem_image_on (Layout.lifted_sub k) (l.recovers.rise_into (l.sub j) j hr)
  constructor
  · rintro ⟨j,ht,stop,before⟩
    refine ⟨j,ht,(hit j (Ioc_subset_Icc_self ht)).mp stop,fun r hr e => before r hr ?_⟩
    exact (hit j ⟨hr.1,hr.2.le.trans ht.2⟩).mpr e
  · rintro ⟨j,ht,stop,before⟩
    refine ⟨j,ht,(hit j (Ioc_subset_Icc_self ht)).mpr stop,fun r hr e => before r hr ?_⟩
    exact (hit j ⟨hr.1,hr.2.le.trans ht.2⟩).mp e

end MandelbrotArea.Periods.Renorm.Coverage.Surface
