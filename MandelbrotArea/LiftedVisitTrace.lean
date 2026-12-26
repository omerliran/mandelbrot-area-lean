module

public import MandelbrotArea.LiftedVisitBasic

/-!
# Components meeting a comparison trace occur on its flanking paths
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G : ℂ → ℂ} {U K T Z Y : Set ℂ} {x : ℂ} {n : ℕ} {i : Idx}
  {u v α β : ℝ}

public theorem LiftedLane.trace_visit (d : LiftedLane E B x n U P G F J i Y)
    (e : T ∈ B.lifted P)
    (f : Flanks E G J T α β u v) (k : Encloses E G F J T K α β u v)
    (h : Z ∈ B.lifted P) (b : (Z ∩ K).Nonempty) :
    Z ∈ E.met B P G α u ∪ E.met B P G β v := by
  obtain ⟨z, hz, hk⟩ := b
  have same {W : Set ℂ} (l : W ∈ B.lifted P) (w : z ∈ W) : Z = W :=
    of_not_not fun ne => disjoint_left.mp (d.layout.disjoint h l ne) hz w
  rcases k.covered hk with (rails | roof) | bottom
  · rcases rails with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact .inl ⟨h, t, Ico_subset_Icc_self ht, hz⟩
    · exact .inr ⟨h, t, Ico_subset_Icc_self ht, hz⟩
  · rw [same e roof]
    exact .inl ⟨e, u, right_mem_Icc.mpr f.first.1.le, f.arriveLeft⟩
  · obtain ⟨s, hs, rfl⟩ := bottom
    rw [same d.start.lifted (d.start.feet (f.base d.sub hs))]
    exact .inl ⟨d.start.lifted, 0, left_mem_Icc.mpr f.first.1.le, d.start.feet (d.sub f.left)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
