module

public import MandelbrotArea.StationaryPrincipal
import MandelbrotArea.PhysicalGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Overlap on the principal inverse

On the small input disk each node stays in the quarter disk at its
cycle mark. These disks are pairwise disjoint, and each mark occurs
at most twice among the positive depths.
-/

open Set Metric
open scoped Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z w : ℂ} {p h : ℕ} {r : ℕ → ℝ} {g : ℂ → ℂ} {K : Set ℂ}

/-- The punctured unit disk in a frame chart omits every cycle mark. -/
public lemma chart_avoids (fr : Frame c z p r) (hh : h < p) (hw : ‖w‖ < 1) (ne : w ≠ 0) :
    ∀ i < p, chart (point c z h) (r h) w ≠ point c z i := by
  intro i hi eq
  obtain ⟨rp, sep, _⟩ := fr h hh
  rcases eq_or_ne h i with rfl | diff
  · exact ne (chart_injective _ rp (eq.trans (chart_zero _ _).symm))
  have short := chart_center (point c z h) w rp
  rw [eq, dist_comm] at short
  exact (mul_lt_of_lt_one_right rp hw).not_ge ((sep i hi diff).trans_eq short)

public theorem principal_overlap (e : ExactMark c z p) (lo : 1 ≤ ‖mulAt c z p‖)
    (hi : ‖mulAt c z p‖ ≤ 2) (s : ∀ i < p, r i = r 0 * ‖mulAt c z i‖)
    (fr : Frame c z p r) (hh : h < p)
    (u : Inverse c (2*p) (chart (point c z h) (r h)) g (ball 0 (1/16)))
    (base : g 0 = point c z h) (sub : K ⊆ ball (0:ℂ) (1/256)) :
    Multiplicity c (2*p) g K 2 := by
  intro y
  let J := (Finset.range (2*p)).filter fun j ↦ y ∈ node c (2*p) g (j+1) '' K
  let i := fun j ↦ label p h (j+1)
  have lt (j) : i j < p := label_lt (Nat.zero_lt_of_lt hh) _ _
  have near (j) (hj : j ∈ J) : dist y (point c z (i j)) < r (i j)/4 := by
    obtain ⟨mem, v, hv, eq⟩ := Finset.mem_filter.mp hj
    have depth : j+1 ≤ 2*p := Finset.mem_range.mp mem
    obtain ⟨mark, _, upper⟩ := principal_bounds e lo hi s fr hh u
      (mem_ball_self (by norm_num)) base (j+1) depth
    have dv := mem_ball.mp (sub hv)
    have growth := (Renorm.Visits.physical_growth (u.analytic (j+1)) (u.injective depth)
      (show 8 * dist v 0 < 1/16 by linarith only [dv])).1
    rw [eq, mark] at growth
    refine growth.trans_lt ?_
    have rp := (fr _ (lt j)).1
    exact (mul_le_mul_of_nonneg_left upper (by positivity)).trans_lt
      (by linarith only [mul_lt_mul_of_pos_right dv rp, rp])
  change J.card ≤ 2
  rcases J.eq_empty_or_nonempty with empty | ⟨k, hk⟩
  · simp [empty]
  refine (Finset.card_le_card ?_).trans (label_count hh (m := 2*p) le_rfl (i k))
  intro j hj
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, ?_⟩
  change i j = i k
  by_contra diff
  have a := (fr _ (lt j)).2.1 _ (lt k) diff
  have b := (fr _ (lt k)).2.1 _ (lt j) (Ne.symm diff)
  rw [dist_comm] at b
  linarith only [a, b, near j hj, near k hk,
    dist_triangle_left (point c z (i j)) (point c z (i k)) y, (fr _ (lt j)).1]

end
end MandelbrotArea.Periods.Stationary
