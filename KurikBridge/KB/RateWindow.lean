module

public import KB.RatePair

/-!
# A common observation disk and the depth of the last fold

Select a subsequence only after the regular landing has been fixed.
This lets the last period grow while the scaled integral of the defect
still tends to zero. Every time used stays inside its original test.
-/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} {P : Phases c} {i : ℕ}

namespace Test

variable (T : P.Test i)

def coeff (w : ℂ) := T.Q (observerMap T.E T.z w) / T.Q T.z

def error (K : Set ℂ) := ∫ w in K, T.D (observerMap T.E T.z w) / ‖T.Q T.z‖

theorem pos_value : 0 < ‖T.Q T.z‖ := T.obs.positive

theorem error_nonneg (K : Set ℂ) : 0 ≤ T.error K :=
  integral_nonneg (fun _ => div_nonneg (T.defect.nonneg _) (norm_nonneg _))

end Test

namespace Landing

variable (H : P.Landing)

theorem window : ∃ (K : Set ℂ) (r : ℝ), IsCompact K ∧ Disjoint K H.S.A ∧
    0 < r ∧ r ≤ H.r ∧
    ∀ᶠ i in atTop, MapsTo (H.W i) (ball 0 r) K := by
  obtain ⟨δ, hδ, hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (H.S.lim.marks.closed.isOpen_compl.mem_nhds H.away)
  have h0 := mem_ball_self (x := (0 : ℂ)) H.pos
  obtain ⟨U, hU, hW⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp H.tends
    _ (half_pos hδ) 0 h0
  rw [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds h0)] at hU
  have hc := H.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hU (hc.preimage_mem_nhds (ball_mem_nhds _ (half_pos hδ))))
  refine ⟨closedBall (H.V 0) δ, min r H.r, isCompact_closedBall _ _,
    disjoint_left.mpr (fun _ hx hy => hs hx hy), lt_min hr H.pos, min_le_right _ _, ?_⟩
  filter_upwards [hW] with i hi
  intro z hz
  obtain ⟨hu, hv⟩ := hr' (ball_subset_ball (min_le_left _ _) hz)
  exact mem_closedBall.mpr ((dist_triangle _ (H.V z) _).trans
    (by linarith [mem_ball.mp (show H.V z ∈ ball _ _ from hv), hi z hu, dist_comm (H.V z) (H.W i z)]))

def horizon (i : ℕ) := P.p ((H.S.test i).n + H.S.d i) - P.p (H.S.test i).n

theorem time_bound {i l : ℕ} (h : H.depth + l + 3 ≤ H.S.d i) :
    H.t i + P.p (H.m i + l) + 1 ≤ H.horizon i := by
  let n := (H.S.test i).n
  let a := n + H.depth + l
  have hm := (strictMono_nat_of_lt_succ P.lt).monotone
  have hl : H.m i ≤ n + H.depth := H.level i
  have h₁ : P.p (H.m i + l) ≤ P.p a := hm (by unfold a; omega)
  have h₂ : P.p (H.m i) ≤ P.p a := hm (by unfold a; omega)
  have h₃ : P.p n ≤ P.p a := hm (by unfold a; omega)
  have h₄ : P.p (a+3) ≤ P.p (n + H.S.d i) := hm (by unfold a; omega)
  have ht : H.t i < 2 * P.p (H.m i) + 1 := Nat.lt_succ_of_le (H.time i)
  have hd := P.double_period a
  have hd' : 2*P.p (a+1) ≤ P.p (a+2) := P.double_period (a+1)
  have hd'' : 2*P.p (a+2) ≤ P.p (a+3) := P.double_period (a+2)
  have hp := P.positive_period a
  unfold horizon
  change _ ≤ P.p (n + H.S.d i) - P.p n
  apply Nat.le_sub_of_add_le
  omega

end Landing
end MandelbrotArea.Kurik.Rate.Phases
