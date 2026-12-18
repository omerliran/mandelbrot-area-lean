module

public import MandelbrotArea
import Ray.Mandelbrot
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Attracting cycles and the critical orbit

If a disk misses the forward critical values, every inverse branch of
every iterate extends to it by successive analytic square roots. All
these branches are bounded there by a common constant. Schwarz's lemma
precludes an attracting periodic point at the center of such a disk.
-/

open Metric Function Filter Set
open scoped Topology

namespace MandelbrotArea

@[expose] public noncomputable def quad (c z : ℂ) := z ^ 2 + c

variable {c p : ℂ} {r : ℝ}

private lemma inverse_branch (hr : 0 < r)
    (avoid : ∀ n : ℕ, (quad c)^[n] c ∉ ball p r)
    (m : ℕ) (a : ℂ) (ha : (quad c)^[m] a = p) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball p r) ∧ g p = a ∧
      ∀ z ∈ ball p r, (quad c)^[m] (g z) = z := by
  induction m generalizing a with
  | zero => exact ⟨id, analyticOnNhd_id, ha.symm, fun _ _ ↦ rfl⟩
  | succ m ih =>
    rw [iterate_succ_apply] at ha
    obtain ⟨h, hol, hp, he⟩ := ih _ ha
    have ana : AnalyticOnNhd ℂ (fun z ↦ h z - c) (ball p r) :=
      fun z hz ↦ (hol z hz).sub analyticAt_const
    have nz : ∀ z ∈ ball p r, h z - c ≠ 0 := by
      intro z hz e
      have eq := he z hz
      rw [sub_eq_zero.mp e] at eq
      exact avoid m (eq.symm ▸ hz)
    obtain ⟨g, ga, _, hg⟩ := ana.exists_root nz (n := 2) (by decide)
    have fg (z : ℂ) (hz : z ∈ ball p r) : quad c (g z) = h z := by
      rw [quad, ← hg z hz, sub_add_cancel]
    have sq : g p ^ 2 = a ^ 2 := add_right_cancel ((fg p (mem_ball_self hr)).trans hp)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e | e
    · refine ⟨g, ga, e, fun z hz ↦ ?_⟩
      rw [iterate_succ_apply, fg z hz, he z hz]
    · refine ⟨fun z ↦ -g z, fun z hz ↦ (ga z hz).neg, by simp [e], fun z hz ↦ ?_⟩
      rw [iterate_succ_apply, show quad c (-g z) = quad c (g z) by simp [quad],
        fg z hz, he z hz]

private lemma preimage_bound {R : ℝ} (hc : ‖c‖ ≤ R) (h2 : 2 ≤ R)
    (n : ℕ) (z : ℂ) (hz : ‖(quad c)^[n] z‖ ≤ R) : ‖z‖ ≤ R := by
  induction n generalizing z with
  | zero => exact hz
  | succ n ih =>
    rw [iterate_succ_apply] at hz
    have le := (norm_sub_le (quad c z) c).trans (add_le_add (ih _ hz) hc)
    rw [quad, add_sub_cancel_right, norm_pow] at le
    by_contra! h
    nlinarith

/-- Every disk centered at an attracting periodic point meets the orbit
of the critical value. The period need not be minimal. -/
public theorem critical_approach {q : ℕ} {μ : ℂ}
    (hp : (quad c)^[q] p = p) (hd : HasDerivAt ((quad c)^[q]) μ p)
    (hμ : ‖μ‖ < 1) (hr : 0 < r) :
    ∃ n : ℕ, (quad c)^[n] c ∈ ball p r := by
  by_contra! avoid
  let R := max (max 2 ‖c‖) (r + ‖p‖)
  have h2 : 2 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc : ‖c‖ ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR : r + ‖p‖ ≤ R := le_max_right _ _
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hμ).mul_const
    ((R + ‖p‖) / r)
  rw [zero_mul] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds zero_lt_one)).exists
  have fix : (quad c)^[q*n] p = p := by rw [iterate_mul, iterate_fixed hp]
  obtain ⟨g, ga, gp, ge⟩ := inverse_branch hr avoid (q*n) p fix
  have maps : MapsTo g (ball p r) (closedBall (g p) (R + ‖p‖)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm, gp]
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    apply preimage_bound hc h2 (q*n)
    rw [ge z hz]
    rw [mem_ball, dist_eq_norm] at hz
    linarith [norm_sub_norm_le z p]
  have bound := Complex.norm_deriv_le_div_of_mapsTo_ball ga.differentiableOn maps hr
  have d := hd.iterate p hp n
  rw [← iterate_mul] at d
  have dg := (ga _ (mem_ball_self hr)).differentiableAt.hasDerivAt
  have comp := d.comp_of_eq p dg gp.symm
  have eq : (quad c)^[q*n] ∘ g =ᶠ[𝓝 p] id := by
    filter_upwards [ball_mem_nhds p hr] with z hz using ge z hz
  have one := (comp.congr_of_eventuallyEq eq.symm).unique (hasDerivAt_id p)
  have h := congrArg norm one
  rw [norm_mul, norm_pow, norm_one] at h
  exact hn.not_ge (h ▸ mul_le_mul_of_nonneg_left bound (pow_nonneg (norm_nonneg μ) n))

/-- A complex parameter with an attracting cycle belongs to the
bounded critical orbit set. -/
public theorem mem_of_attracting {q : ℕ} {μ : ℂ} (hq : 0 < q)
    (hp : (quad c)^[q] p = p) (hd : HasDerivAt ((quad c)^[q]) μ p)
    (hμ : ‖μ‖ < 1) : c ∈ M := by
  rw [M_eq_multibrot, ← mandelbrot_eq_multibrot]
  change ¬Tendsto (fun n ↦ ‖(quad c)^[n] c‖) atTop atTop
  intro escape
  obtain ⟨N, hN⟩ := eventually_atTop.mp (escape.eventually (eventually_gt_atTop (‖p‖ + 1)))
  let S := (fun n ↦ (quad c)^[n] c) '' Iio N
  have closed : IsClosed S := ((finite_Iio N).image _).isClosed
  have out : p ∈ Sᶜ := by
    rintro ⟨n, _, e⟩
    have h := hN (q*N + n) (by have := Nat.le_mul_of_pos_left N hq; omega)
    change ‖p‖ + 1 < ‖(quad c)^[q*N + n] c‖ at h
    change (quad c)^[n] c = p at e
    rw [iterate_add_apply, e, iterate_mul, iterate_fixed hp] at h
    linarith
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds out)
  obtain ⟨m, hm⟩ := critical_approach hp hd hμ (lt_min hr zero_lt_one)
  rcases lt_or_ge m N with l | l
  · exact (hrS (ball_subset_ball (min_le_left _ _) hm)) ⟨m, l, rfl⟩
  · have h : ‖p‖ + 1 < ‖(quad c)^[m] c‖ := hN m l
    rw [mem_ball, dist_eq_norm] at hm
    linarith [norm_sub_norm_le ((quad c)^[m] c) p, min_le_right r 1]

public theorem quad_deriv (c z : ℂ) : HasDerivAt (quad c) (2 * z) z := by
  unfold quad
  simpa using (hasDerivAt_pow 2 z).add_const c

end MandelbrotArea
