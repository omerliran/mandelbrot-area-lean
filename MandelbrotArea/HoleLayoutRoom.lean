module

public import MandelbrotArea.HoleLayoutBasic

/-!
# A common enlargement of finitely many analytic disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {Idx : Type} {U : Set ℂ}

private lemma Holes.enlarged_eventually (D : Holes Idx) (i : Idx)
    (o : IsOpen U) (s : D.hole i ⊆ U) :
    ∀ᶠ r in 𝓝 (1:ℝ), D.enlarged i r ⊆ U := by
  have p := (D.analytic i).continuousOn.isOpen_inter_preimage isOpen_ball o
  obtain ⟨δ,h,t⟩ := (isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open p
    (fun _ m => ⟨closedBall_subset_ball (D.extra i) m,s (mem_image_of_mem _ m)⟩)
  rw [thickening_closedBall h zero_le_one] at t
  filter_upwards [eventually_lt_nhds (lt_add_of_pos_left 1 h)] with r hr
  exact image_subset_iff.mpr fun _ m => (t (ball_subset_ball hr.le m)).2

/-- Compactness gives pairwise room to enlarge the disks, and finiteness
allows all the enlargements to use the same radius. -/
public theorem Holes.room [Fintype Idx] (D : Holes Idx) : ∃ r, D.Room r := by
  have small : ∀ᶠ r in 𝓝 (1:ℝ), ∀ i, r < D.radius i :=
    eventually_all.mpr fun i => eventually_lt_nhds (D.extra i)
  have apart : ∀ᶠ r in 𝓝 (1:ℝ), ∀ i j : Idx, i ≠ j →
      Disjoint (D.enlarged i r) (D.enlarged j r) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ n => (n e).elim
    obtain ⟨δ,h,t⟩ := (D.apart e).exists_thickenings (D.compact i) (D.compact j).isClosed
    filter_upwards [D.enlarged_eventually i isOpen_thickening (self_subset_thickening h _),
      D.enlarged_eventually j isOpen_thickening (self_subset_thickening h _)] with r a b
    exact fun _ => t.mono a b
  have large : ∀ᶠ r in 𝓝[>] (1:ℝ), 1 < r := self_mem_nhdsWithin
  obtain ⟨r,l,s,t⟩ := (large.and ((small.and apart).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨r,l,s,fun i j => t i j⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
