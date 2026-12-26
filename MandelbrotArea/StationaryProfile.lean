module

public import MandelbrotArea.StationaryPeak
public import MandelbrotArea.StationaryResidue
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Normalization at a mark of minimum radius

The smallest chart separates every pair of poles. A single maximum on
the quarter circle controls both the analytic numerator near the center
and the simple coefficients throughout the cycle.
-/

open Metric

namespace MandelbrotArea.Periods.Stationary
noncomputable section

/-- A separated rational differential with a bounded analytic numerator
after normalization by a common scale. -/
public structure Profile (q H : ℂ → ℂ) (M : ℝ) : Prop where
  one : 1 ≤ M
  an : AnalyticOnNhd ℂ H (ball 0 (1/4))
  bound : ∀ w ∈ ball (0:ℂ) (1/4), ‖H w‖ ≤ 1
  val : ∀ w ∈ ball (0:ℂ) (1/4), w ≠ 0 → H w = w^2 * q w / (M:ℂ)
  data : ∃ (I : Finset ℕ) (e b : ℕ → ℂ) (h : ℕ), h ∈ I ∧ e h = 0 ∧
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ dist (e i) (e j)) ∧
    (∀ i ∈ I, ‖b i‖ ≤ 132*M) ∧ (∀ w, q w = ∑ i ∈ I, pole (e i) (b i) w) ∧
    (∀ w ∈ sphere (0:ℂ) (1/4), ‖q w‖ ≤ 16*M) ∧
    ∃ w ∈ sphere (0:ℂ) (1/4), M ≤ ‖q w‖

/-- At any mark of minimum radius the pullback admits a normalized profile. -/
public theorem profile {c z : ℂ} {p h : ℕ} {r : ℕ → ℝ} {b : ℕ → ℂ}
    (e : ExactMark c z p) (lo : 1 ≤ ‖mulAt c z p‖) (hi : ‖mulAt c z p‖ ≤ 2)
    (s : ∀ i < p, r i = r 0 * ‖mulAt c z i‖) (fr : Frame c z p r)
    (close : b p = b 0) (step : ∀ i < p, b i = 2*point c z i*b (i+1) + 1/point c z i)
    (hh : h < p) (small : ∀ j < p, r h ≤ r j) :
    ∃ (M : ℝ) (H : ℂ → ℂ),
      Profile (pull (differential p (point c z) b) (chart (point c z h) (r h))) H M := by
  let X i := coord (point c z h) (r h) (point c z i)
  let B i := (r h : ℂ) * b i
  let q := pull (differential p (point c z) b) (chart (point c z h) (r h))
  have rp := (fr h hh).1
  have sep : ∀ i ∈ Finset.range p, ∀ j ∈ Finset.range p, i ≠ j → 1 ≤ dist (X i) (X j) := by
    intro i mi j mj diff
    have i0 := Finset.mem_range.mp mi
    have j0 := Finset.mem_range.mp mj
    unfold X
    rw [coord_dist _ _ _ rp, le_div_iff₀ rp, one_mul]
    exact (small i i0).trans ((fr i i0).2.1 j j0 diff)
  have form : q = fun w ↦ ∑ i ∈ Finset.range p, pole (X i) (B i) w :=
    pull_chart p _ _ _ rp
  have mem := Finset.mem_range.mpr hh
  have zero : X h = 0 := coord_self _ _
  obtain ⟨M, H, one, base, an, val, bound, w, edge, hit⟩ := peak mem zero sep form
  have pos := zero_lt_one.trans_le one
  have sub : closedBall (0:ℂ) (1/4) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have poles (i) (mi : i ∈ Finset.range p) : ‖B i‖ ≤ 132*M := by
    have l := Finset.mem_range.mp mi
    have m : max 1 ‖B h‖ ≤ 4*M := max_le (by linarith only [one]) base
    apply (residue_scaled e lo hi s fr close step hh l (small i l)).trans
    change 33 * max 1 ‖B h‖ ≤ 132*M
    linarith only [m]
  have on_circle (v : ℂ) (hv : v ∈ sphere (0:ℂ) (1/4)) : ‖H v‖ = (1/4:ℝ)^2 * ‖q v‖ := by
    have nv : ‖v‖ = (1/4 : ℝ) := by simpa only [mem_sphere, dist_zero_right] using hv
    have nz : v ≠ 0 := norm_pos_iff.mp (by rw [nv]; norm_num)
    rw [val v (sub (sphere_subset_closedBall hv)) nz, norm_mul, norm_pow, nv]
  refine ⟨M, fun u ↦ H u / (M:ℂ), one, ?_, ?_, ?_, Finset.range p, X, B, h, mem, zero, sep,
    poles, congrFun form, ?_, w, edge, ?_⟩
  · intro u hu
    exact (an _ (sub (ball_subset_closedBall hu))).div_const
  · intro u hu
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg pos.le, div_le_one pos]
    exact bound u (ball_subset_closedBall hu)
  · intro u hu nz
    rw [val u (sub (ball_subset_closedBall hu)) nz]
  · intro u hu
    have le := bound u (sphere_subset_closedBall hu)
    rw [on_circle u hu] at le
    change ‖q u‖ ≤ 16*M
    linarith only [le]
  · rw [on_circle w edge] at hit
    change M ≤ ‖q w‖
    linarith only [hit, one]

end
end MandelbrotArea.Periods.Stationary
