module

public import MandelbrotArea.CloseReturns
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized critical polynomials on a disk free of centers

Take an analytic root of order 2^n of the (n+m)-th critical iterate.
For fixed m these roots are bounded, and eventually bounded away from
zero on the concentric disk of half the radius.
-/

open Filter Metric Set Function
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

private lemma upper {z : ℂ} (hz : ‖z‖ ≤ 3) (n : ℕ) :
    ‖critical n z‖ ≤ (8:ℝ)^(2^n:ℕ)/2 := by
  induction n with
  | zero => simpa [critical] using hz.trans (by norm_num : (3:ℝ) ≤ 8/2)
  | succ n ih =>
    have le := pow_le_pow_left₀ (norm_nonneg _) ih 2
    have h : 8 ≤ (8:ℝ)^(2^n:ℕ) := le_self_pow₀ (by norm_num) (by positivity)
    rw [critical, pow_succ (2:ℕ), pow_mul]
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    nlinarith

public lemma lower_escaped {z : ℂ} (hz : ‖z‖ ≤ 3) {m : ℕ} (he : 16 ≤ ‖critical m z‖)
    (n : ℕ) : 2*(8:ℝ)^(2^n:ℕ) ≤ ‖critical (n+m) z‖ := by
  induction n with
  | zero => norm_num; exact he
  | succ n ih =>
    have h : 8 ≤ (8:ℝ)^(2^n:ℕ) := le_self_pow₀ (by norm_num) (by positivity)
    have e := norm_sub_norm_le (critical (n+m) z ^ 2) (-z)
    rw [sub_neg_eq_add, norm_pow, norm_neg] at e
    rw [Nat.succ_add, critical, pow_succ (2:ℕ), pow_mul]
    nlinarith [pow_le_pow_left₀ (by positivity) ih 2]

private lemma power_compare (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, 3*(n+m+1) ≤ 2^n := by
  have h (n : ℕ) (hn : 4 ≤ n) : 4*n ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ]; omega
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop (3*m+3)] with n hn hm
  have := h n hn
  omega

private lemma root_lower {z : ℂ} (ne : z ∉ centers) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, (1/2:ℝ)^(2^n:ℕ) ≤ ‖critical (n+m) z‖ := by
  filter_upwards [power_compare m, (tendsto_add_atTop_nat m).eventually
    (eventual_lower ne)] with n hn h
  apply le_trans _ h
  rw [show (1/8:ℝ) = (1/2:ℝ)^3 by norm_num, ← pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn

public lemma schwarz_local {f : ℂ → ℂ} {a w : ℂ} {R C : ℝ}
    (ha : AnalyticOnNhd ℂ f (ball a R)) (hR : 0 < R)
    (bound : ∀ z ∈ ball a R, ‖f z‖ ≤ C) (hw : w ∈ ball a R) :
    dist (f w) (f a) ≤ 2*C/R * dist w a := by
  refine Complex.dist_le_div_mul_dist_of_mapsTo_ball ha.differentiableOn ?_ hw
  intro z hz
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [bound z hz,bound a (mem_ball_self hR)])

/-- Equicontinuity on compact subsets promotes a pointwise lower
bound to a uniform bound with a factor of two loss. -/
private lemma uniform_root {c : ℂ} {R C : ℝ} (hR : 0 < R) (hC : 0 < C) {g : ℕ → ℂ → ℂ}
    (ana : ∀ n, AnalyticOnNhd ℂ (g n) (ball c R))
    (up : ∀ n, ∀ z ∈ ball c R, ‖g n z‖ ≤ C)
    (low : ∀ z ∈ ball c R, ∀ᶠ n in atTop, 1/2 ≤ ‖g n z‖) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall c (R/2), 1/4 ≤ ‖g n z‖ := by
  let d := min (R/2) (1/4 / (2*C/(R/2)))
  have pos : 0 < d := by unfold d; positivity
  let K := closedBall c (R/2)
  obtain ⟨s,hs,fin,cov⟩ := (isCompact_closedBall c (R/2)).elim_finite_subcover_image
    (b := K) (c := fun z ↦ ball z d) (fun _ _ ↦ isOpen_ball)
    (fun z hz ↦ mem_iUnion₂.mpr ⟨z,hz,mem_ball_self pos⟩)
  have good : ∀ᶠ n in atTop, ∀ z ∈ s, 1/2 ≤ ‖g n z‖ :=
    (eventually_all_finite fin).mpr fun z hz ↦
      low z (closedBall_subset_ball (half_lt_self hR) (hs hz))
  filter_upwards [good] with n hn w hw
  obtain ⟨z,hz,near⟩ := mem_iUnion₂.mp (cov hw)
  have sub : ball z (R/2) ⊆ ball c R := by
    intro u hu
    apply mem_ball.mpr
    linarith [mem_ball.mp hu, mem_closedBall.mp (hs hz), dist_triangle u z c]
  have b := schwarz_local ((ana n).mono sub) (half_pos hR) (fun u hu ↦ up n u (sub hu))
    (ball_subset_ball (min_le_left _ _) near)
  have e : 2*C/(R/2) * dist w z ≤ 1/4 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < 2*C/(R/2))]
    exact (mem_ball.mp near).le.trans (min_le_right _ _)
  rw [dist_comm, dist_eq_norm] at b
  linarith [hn z hz,norm_sub_norm_le (g n z) (g n w)]

/-- Root functions needed for the center-density proof. -/
public theorem uniform_roots {c : ℂ} {R : ℝ} (hR : 0 < R)
    (small : ∀ z ∈ ball c R, ‖z‖ ≤ 3) (free : ∀ z ∈ ball c R, z ∉ centers) (m : ℕ) :
    ∃ (n : ℕ) (g : ℂ → ℂ), AnalyticOnNhd ℂ g (ball c R) ∧
      (∀ z ∈ ball c R, critical (n+m) z = g z ^ (2^n:ℕ)) ∧
      ∀ z ∈ closedBall c (R/2), 1/4 ≤ ‖g z‖ := by
  have ex (n : ℕ) : ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball c R) ∧
      ∀ z ∈ ball c R, critical (n+m) z = g z ^ (2^n:ℕ) := by
    have an : AnalyticOnNhd ℂ (critical (n+m)) (ball c R) :=
      fun z _ ↦ (critical_entire _).analyticAt z
    obtain ⟨g,a,_,e⟩ := an.exists_root (fun z h eq ↦ free z h ⟨_,eq⟩)
      (n := (2^n:ℕ)) (by positivity)
    exact ⟨g,a,e⟩
  choose g ana eq using ex
  let C := (8:ℝ)^(2^m:ℕ)
  have up (n : ℕ) (z : ℂ) (hz : z ∈ ball c R) : ‖g n z‖ ≤ C := by
    have h := upper (small z hz) (n+m)
    rw [eq n z hz, norm_pow, Nat.add_comm n m, pow_add, pow_mul] at h
    exact le_of_pow_le_pow_left₀ (by positivity : (2^n:ℕ) ≠ 0)
      (by unfold C; positivity) (h.trans (half_le_self (by positivity)))
  have lo (z : ℂ) (hz : z ∈ ball c R) : ∀ᶠ n in atTop, 1/2 ≤ ‖g n z‖ := by
    filter_upwards [root_lower (free z hz) m] with n h
    rw [eq n z hz, norm_pow] at h
    exact le_of_pow_le_pow_left₀ (by positivity) (norm_nonneg _) h
  obtain ⟨n,h⟩ := (uniform_root hR (by unfold C; positivity : 0 < C) ana up lo).exists
  exact ⟨n,g n,ana n,eq n,h⟩

end
end MandelbrotArea.Periods
