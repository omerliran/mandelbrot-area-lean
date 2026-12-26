module

public import MandelbrotArea.MoveHitBasic

/-!
# Transporting every visited component by the same deck transformation
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G Q : ℂ → ℂ} {U Y : Set ℂ} {x : ℂ} {n : ℕ} {i : Idx} {s t : ℝ}

public theorem LiftedLane.met_move (l : LiftedLane E B x n U P G F J i Y)
    (d : Deck P Q) (j : s ∈ J) (b₀ : t ≤ 1)
    (p₀ : ∀ Z ∈ B.lifted P, Q '' Z ∈ B.lifted P) :
    E.met B P (Q ∘ G) s t = (fun Z => Q '' Z) '' E.met B P G s t := by
  apply Subset.antisymm
  · rintro T ⟨target, u, m, hit⟩
    have v := l.recovers.rise_into (l.sub j) j (Icc_subset_Icc_right b₀ m)
    change Q (E.rise G s u) ∈ T at hit
    have outside : P (E.rise G s u) ∉ B.region := by
      rw [← d.over _ v]
      exact Layout.lifted_exterior target hit
    obtain ⟨Z, k, reached⟩ := (B.lifted_iff P v).mpr outside
    refine ⟨Z, ⟨k, u, m, reached⟩, ?_⟩
    by_contra ne
    exact disjoint_left.mp (l.layout.disjoint (p₀ Z k) target ne) (mem_image_of_mem Q reached) hit
  rintro _ ⟨Z, ⟨k, u, m, reached⟩, rfl⟩
  exact ⟨p₀ Z k, u, m, mem_image_of_mem Q reached⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
