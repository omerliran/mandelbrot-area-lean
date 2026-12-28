module

public import MandelbrotArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# A disk of perturbations reaching the Mandelbrot boundary

A nonreal center and a disk of radius 1/32 give a counterexample to the
second strict inequality in Question 5.1 of Watanabe (arXiv:2206.06702).
The compact set below traps zero for every sequence of allowed parameters.
-/

open Set Metric
open scoped Topology

noncomputable section

namespace MandelbrotArea.Noise

@[expose] public def center : ℂ := ⟨9/40, -3/160⟩
@[expose] public def mid : ℂ := ⟨3/10, -3/20⟩
private def u : ℂ := ⟨4/5, 3/5⟩

private lemma unit_u : ‖u‖ = 1 := by
  have h : ‖u‖ ^ 2 = 1 := by norm_num [Complex.sq_norm, Complex.normSq_apply, u]
  nlinarith [norm_nonneg u]

private lemma disk_bound (v : ℂ) (hv : ‖v‖ ≤ 1) :
    ‖8*v-1+2*u*(v-1)^2‖ ≤ 7 := by
  have hx := abs_le.mp ((Complex.abs_re_le_norm v).trans hv)
  have hy := abs_le.mp ((Complex.abs_im_le_norm v).trans hv)
  have hs : v.re^2 + v.im^2 ≤ 1 := by
    have h := (sq_le_sq₀ (norm_nonneg v) (by norm_num : (0:ℝ) ≤ 1)).mpr hv
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simpa [sq] using h
  have hq : 0 ≤ 5*v.re^2 + 12*v.re + 5*v.im^2 - 24*v.im + 35 := by
    nlinarith [sq_nonneg (v.re+6/5), sq_nonneg v.im, hy.2]
  have eq : ‖8*v-1+2*u*(v-1)^2‖^2 - 49 =
      -24/5*(1-v.re)*(4+2*v.re+v.im) +
      4/5*(v.re^2+v.im^2-1)*(5*v.re^2+12*v.re+5*v.im^2-24*v.im+35) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [u, sq, Complex.mul_re, Complex.mul_im]
    ring
  have ha := mul_nonneg (sub_nonneg.mpr hx.2)
    (show 0 ≤ 4+2*v.re+v.im by linarith [hx.1,hy.1])
  have hb := mul_nonneg (sub_nonneg.mpr hs) hq
  nlinarith only [ha, hb, eq]

private lemma bound (z : ℂ) (hz : z ∈ closedBall mid (1/4)) :
    ‖z^2+center-mid‖ ≤ 7/32 := by
  rw [mem_closedBall, dist_eq_norm] at hz
  let v := 4 * (z-mid) / u
  have hv : ‖v‖ ≤ 1 := by
    simp only [v, norm_div, norm_mul, unit_u, div_one]
    norm_num
    linarith
  have hu : u ≠ 0 := norm_pos_iff.mp (by rw [unit_u]; norm_num)
  have vz : z = mid + u*v/4 := by unfold v; field_simp; ring
  have a : mid = 1/2-u/4 := by apply Complex.ext <;> norm_num [mid,u]
  have b : center = 1/4-u/32 := by apply Complex.ext <;> norm_num [center,u]
  have he : z^2+center-mid = u*(8*v-1+2*u*(v-1)^2)/32 := by
    rw [vz, a, b]
    ring
  rw [he, norm_div, norm_mul, unit_u, one_mul]
  norm_num
  linarith [disk_bound v hv]

@[expose] public def trap : Set ℂ := insert 0 (closedBall mid (1/4))

public lemma stays {a z : ℂ} (ha : a ∈ closedBall center (1/32)) (hz : z ∈ trap) :
    z^2 + a ∈ trap := by
  have hb : ‖z^2+center-mid‖ ≤ 7/32 := by
    rcases (show z = 0 ∨ z ∈ closedBall mid (1/4) from hz) with rfl|h
    · apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 7/32)).mp
      norm_num [Complex.sq_norm, Complex.normSq_apply, center, mid]
    · exact bound z h
  apply mem_insert_of_mem
  rw [mem_closedBall, dist_eq_norm] at ha ⊢
  rw [show z^2+a-mid = (z^2+center-mid)+(a-center) by ring]
  exact (norm_add_le _ _).trans (by linarith)

private lemma compact_trap : IsCompact trap :=
  (isCompact_closedBall mid (1/4)).insert 0

public lemma parameters : closedBall center (1/32) ⊆ M := by
  intro a ha
  obtain ⟨R, hR⟩ := compact_trap.isBounded.exists_norm_le
  refine ⟨R, fun n ↦ hR _ ?_⟩
  induction n with
  | zero => exact mem_insert _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact stays ha ih

private lemma outside {t : ℝ} (ht : 0 < t) : (1/4+(t:ℂ)) ∉ M := by
  rintro ⟨R, hR⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (R/t)
  have h (k : ℕ) : ∃ x : ℝ, k*t ≤ x ∧
      (fun z : ℂ ↦ z^2 + (1/4+(t:ℂ)))^[k] 0 = x := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨x,hx,he⟩ := ih
      refine ⟨x^2+(1/4+t), ?_, ?_⟩
      · push_cast
        nlinarith [sq_nonneg (x-1/2)]
      · rw [Function.iterate_succ_apply', he]
        push_cast
        rfl
  obtain ⟨x,hx,he⟩ := h n
  specialize hR n
  rw [he, Complex.norm_real, Real.norm_eq_abs] at hR
  exact (div_lt_iff₀ ht |>.mp hn).not_ge (hx.trans ((le_abs_self x).trans hR))

private lemma cusp_dist : dist (1/4:ℂ) center = 1/32 := by
  rw [dist_eq_norm]
  have a : (1/4:ℂ)-center = u/32 := by
    apply Complex.ext <;> norm_num [center, u]
  rw [a, norm_div, unit_u]
  norm_num

private lemma cusp : (1/4:ℂ) ∈ frontier M := by
  refine ⟨subset_closure (parameters (mem_closedBall.mpr cusp_dist.le)), fun h ↦ ?_⟩
  obtain ⟨δ, hd, hi⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  apply outside (half_pos hd)
  apply hi
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (half_pos hd)]
  exact half_lt_self hd

public theorem distance : infDist center (frontier M) = 1/32 := by
  refine le_antisymm ((infDist_le_dist_of_mem cusp).trans (by
    rw [dist_comm, cusp_dist])) ((le_infDist ⟨_, cusp⟩).mpr ?_)
  intro w hw
  rw [dist_comm]
  exact le_of_not_gt fun h ↦ hw.2
    (interior_maximal (ball_subset_closedBall.trans parameters) isOpen_ball (mem_ball.mpr h))

/-- All parameters from the given disk preserve one nonempty compact set. -/
@[expose] public def Traps (c : ℂ) (r : ℝ) : Prop :=
  ∃ S : Set ℂ, S.Nonempty ∧ IsCompact S ∧
    ∀ a ∈ closedBall c r, ∀ z ∈ S, z^2+a ∈ S

/-- Threshold for disappearance of such a set. -/
@[expose] public def radius (c : ℂ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ¬ Traps c r}

private lemma large : ¬ Traps center 10 := by
  rintro ⟨S, hn, hk, ht⟩
  obtain ⟨z, hz, hm⟩ := hk.exists_isMaxOn hn continuous_norm.continuousOn
  have a : (0:ℂ) ∈ closedBall center 10 := by
    rw [mem_closedBall, dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 10)).mp
    norm_num [Complex.sq_norm, Complex.normSq_apply, center]
  have b : (4:ℂ) ∈ closedBall center 10 := by
    rw [mem_closedBall, dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 10)).mp
    norm_num [Complex.sq_norm, Complex.normSq_apply, center]
  have v : ‖z^2+0‖ ≤ ‖z‖ := hm (ht 0 a z hz)
  have w : ‖z^2+4‖ ≤ ‖z‖ := hm (ht 4 b z hz)
  have q := norm_sub_le (z^2+4) (z^2+0)
  rw [show z^2+4-(z^2+0) = 4 by ring] at q
  norm_num [norm_pow] at v q
  nlinarith

/-- The strict inequality fails even at a nonreal interior point. -/
public theorem threshold_counterexample :
    center.im ≠ 0 ∧ center ∈ interior M ∧ infDist center (frontier M) = 1/32 ∧
    Traps center (1/32) ∧ ¬ radius center < infDist center (frontier M) := by
  have t : Traps center (1/32) :=
    ⟨trap, ⟨0, mem_insert _ _⟩, compact_trap, fun _ ha _ hz ↦ stays ha hz⟩
  refine ⟨by norm_num [center], interior_maximal (ball_subset_closedBall.trans parameters)
    isOpen_ball (mem_ball_self (by norm_num)), distance, t, ?_⟩
  rw [distance, not_lt]
  apply le_csInf (show {r : ℝ | 0 ≤ r ∧ ¬ Traps center r}.Nonempty from
    ⟨10, by norm_num, large⟩)
  intro r hr
  by_contra! h
  apply hr.2
  obtain ⟨S, hn, hk, ht⟩ := t
  exact ⟨S, hn, hk, fun a ha ↦ ht a (closedBall_subset_closedBall h.le ha)⟩

end MandelbrotArea.Noise
