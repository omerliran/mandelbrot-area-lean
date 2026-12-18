module

public import MandelbrotArea.RootBounds
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Centers approach every boundary point

If a disk about a bounded parameter is free of parameters where zero
is periodic, a fixed fraction of the disk consists of bounded parameters.
The proof uses analytic roots and Schwarz's lemma.
-/

open Filter Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

public theorem center_free_disk {c : ℂ} (hc : c ∈ M) {R : ℝ} (hR : 0 < R)
    (h1 : R ≤ 1) (free : ∀ z ∈ ball c R, z ∉ centers) : ball c (R/64) ⊆ M := by
  have small (z) (hz : z ∈ ball c R) : ‖z‖ ≤ 3 := by
    have hz' := mem_ball.mp hz
    rw [dist_eq_norm] at hz'
    have b : ‖c‖ ≤ 2 := critical_bound hc 0
    linarith [norm_sub_norm_le z c]
  intro w hw
  by_contra he
  have wn : w ∈ ball c (R/2) := ball_subset_ball (by linarith : R/64 ≤ R/2) hw
  have wR : w ∈ ball c R := ball_subset_ball (half_le_self hR.le) wn
  obtain ⟨m,hm⟩ := ((escape_large he).eventually (eventually_ge_atTop 16)).exists
  obtain ⟨n,g,an,eq,low⟩ := uniform_roots hR small free m
  have g0 (z) (hz : z ∈ ball c (R/2)) : 0 < ‖g z‖ :=
    lt_of_lt_of_le (by norm_num) (low z (ball_subset_closedBall hz))
  have inv : AnalyticOnNhd ℂ g⁻¹ (ball c (R/2)) :=
    (an.mono (ball_subset_ball (half_le_self hR.le))).inv
      (fun z hz ↦ norm_pos_iff.mp (g0 z hz))
  have bd (z) (hz : z ∈ ball c (R/2)) : ‖g⁻¹ z‖ ≤ 4 := by
    rw [Pi.inv_apply,norm_inv,inv_le_comm₀ (g0 z hz) (by norm_num), ← one_div]
    exact low _ (ball_subset_closedBall hz)
  have b := schwarz_local inv (half_pos hR) bd wn
  have t : 2*4/(R/2) * dist w c < 1/4 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (half_pos hR)]
    linarith [mem_ball.mp hw]
  have m0 : (1/2:ℝ) ≤ ‖g⁻¹ c‖ := by
    have h := critical_bound hc (n+m)
    rw [eq _ (mem_ball_self hR), norm_pow] at h
    have le : ‖g c‖ ≤ 2 :=
      le_of_pow_le_pow_left₀ (by positivity : (2^n:ℕ) ≠ 0) (by norm_num)
        (h.trans (le_self_pow₀ (by norm_num) (by positivity)))
    rw [Pi.inv_apply, norm_inv, ← one_div]
    exact one_div_le_one_div_of_le (g0 c (mem_ball_self (half_pos hR))) le
  have m1 : ‖g⁻¹ w‖ ≤ 1/8 := by
    have h := lower_escaped (small w wR) hm n
    rw [eq _ wR, norm_pow] at h
    have le : 8 ≤ ‖g w‖ :=
      le_of_pow_le_pow_left₀ (by positivity : (2^n:ℕ) ≠ 0) (norm_nonneg _)
        (le_trans (le_mul_of_one_le_left (by positivity) (by norm_num)) h)
    rw [Pi.inv_apply,norm_inv,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) le
  rw [dist_comm, dist_eq_norm] at b
  linarith [norm_sub_norm_le (g⁻¹ c) (g⁻¹ w)]

public theorem boundary_centers : frontier M ⊆ closure centers := by
  intro c hc
  rw [Metric.mem_closure_iff]
  intro ε he
  by_contra! out
  let R := min ε 1
  have p : 0 < R := lt_min he zero_lt_one
  have free (z) (hz : z ∈ ball c R) : z ∉ centers := by
    intro h
    exact (out z h).not_gt (by rw [dist_comm]; exact (mem_ball.mp hz).trans_le (min_le_left _ _))
  exact hc.2 (mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (ball_mem_nhds c (show 0 < R/64 by positivity))
      (center_free_disk (frontier_subset hc).1 p (min_le_right _ _) free)))

public theorem boundary_approximated : frontier M ⊆ closure (⋃ q, test q) :=
  boundary_centers.trans (closure_mono centers_subset)

end
end MandelbrotArea.Periods
