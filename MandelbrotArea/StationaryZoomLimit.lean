module

public import MandelbrotArea.StationaryZoom
public import MandelbrotArea.StationaryAffine
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform affine approximation at the smallest mark

The complex chart sends the chosen nearest mark to one. Every prefix
becomes injective on growing disks. Dividing out the slope at zero gives
uniform convergence to the identity for both values and derivatives.
For the full return the slope itself tends to one.
-/

open Set Filter Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus

variable {ι : Type*} {A : ι → Focus} {l : Filter ι}
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) l (𝓝 1))

include mu in
/-- One eventually valid disk works for all depths through the first return. -/
public theorem zoom_inj (R : ℝ) :
    ∀ᶠ i in l, ∀ k ≤ (A i).p, InjOn ((A i).G k) (ball 0 R) := by
  let M := max R 1
  have m : 1 ≤ M := le_max_right _ _
  filter_upwards [Sample.growing (A := fun i ↦ (A i).toSample) mu
    (show 1 ≤ 16*M by linarith only [m])] with i all k hk
  exact ((A i).G_inj (zero_lt_one.trans_le m) (all _ (A i).hh) hk).mono
    (ball_subset_ball (le_max_left _ _))

include mu in
/-- Value and slope errors of every normalized prefix are uniformly small
on a prescribed closed disk. -/
public theorem zoom_close (R : ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i in l, ∀ k ≤ (A i).p, ∀ x ∈ closedBall (0 : ℂ) R,
      ‖(A i).W k x - x‖ ≤ ε ∧ ‖deriv ((A i).G k) x / (A i).d k - 1‖ ≤ ε := by
  let M := max R 1
  have m : 1 ≤ M := le_max_right _ _
  have mp := zero_lt_one.trans_le m
  have η := div_pos ep mp
  let T := 32*M + 128*M/(ε/M)
  have tp : 0 < T := by unfold T; positivity
  filter_upwards [zoom_inj mu T] with i all k hk x hx
  have xm : dist x 0 ≤ M := (mem_closedBall.mp hx).trans (le_max_left _ _)
  have inner : 32 * dist x 0 ≤ T := (mul_le_mul_of_nonneg_left xm (by norm_num :
    (0 : ℝ) ≤ 32)).trans (le_add_of_nonneg_right (by positivity))
  have small : 128 * dist x 0 / T ≤ ε/M := by
    rw [div_le_iff₀ tp, mul_comm (ε/M), ← div_le_iff₀ η]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left xm
      (by norm_num : (0 : ℝ) ≤ 128)) η.le).trans (le_add_of_nonneg_left (by positivity))
  have an : AnalyticOnNhd ℂ ((A i).G k) (ball 0 T) :=
    fun z _ ↦ ((A i).G_entire k).analyticAt z
  have v := affine_bound tp an (all k hk) inner
  have d := affine_deriv_bound tp an (all k hk) inner
  rw [(A i).G_deriv, sub_zero] at v
  rw [(A i).G_deriv] at d
  have nz := (A i).d_ne hk
  constructor
  · rw [W, div_sub' nz, norm_div, div_le_iff₀ (norm_pos_iff.mpr nz)]
    apply v.trans
    rw [mul_right_comm]
    have b := mul_le_mul small xm dist_nonneg η.le
    rw [div_mul_cancel₀ _ mp.ne'] at b
    exact mul_le_mul_of_nonneg_right b (norm_nonneg _)
  rw [div_sub_one nz, norm_div, div_le_iff₀ (norm_pos_iff.mpr nz)]
  exact d.trans (mul_le_mul_of_nonneg_right (small.trans (div_le_self ep.le m)) (norm_nonneg _))

private lemma restore_scale {a d z : ℂ} {M ε : ℝ}
    (mp : 0 < M) (ep : 0 < ε) (nz : d ≠ 0) (hi : ‖d‖ ≤ 2)
    (near : ‖d - 1‖ ≤ ε/(2+M)) (small : ‖a/d - z‖ ≤ ε/(2+M)) (b : ‖z‖ ≤ M) :
    ‖a - z‖ ≤ ε := by
  have e : a-z = d*(a/d-z) + (d-1)*z := by
    rw [mul_sub, mul_div_cancel₀ _ nz, sub_mul, one_mul, sub_add_sub_cancel]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul hi small (norm_nonneg _) (by norm_num))
    (mul_le_mul near b (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [mul_comm (2 : ℝ), ← mul_add, div_mul_cancel₀ _ (by positivity)]

include mu in
/-- The first return converges to the identity in the original complex
chart, including its derivative, without dividing by its multiplier. -/
public theorem return_close (R : ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ closedBall (0 : ℂ) R,
      ‖(A i).Hret x - x‖ ≤ ε ∧ ‖deriv ((A i).Hret) x - 1‖ ≤ ε := by
  let M := max R 1
  have m : 1 ≤ M := le_max_right _ _
  have mp := zero_lt_one.trans_le m
  have e : 0 < ε/(2+M) := by positivity
  have lim := Sample.complex_limit (A := fun i ↦ (A i).toSample) mu
  filter_upwards [zoom_close mu R e, Metric.tendsto_nhds.mp lim _ e] with i close near x hx
  rw [dist_eq_norm] at near
  obtain ⟨v,d⟩ := close _ le_rfl x hx
  have base : (A i).G (A i).p 0 = 0 := (A i).G_last
  rw [W, base, sub_zero, d_last] at v
  rw [d_last] at d
  have nz := norm_pos_iff.mp (zero_lt_one.trans (A i).lo)
  have b : ‖x‖ ≤ M := (mem_closedBall_zero_iff.mp hx).trans (le_max_left _ _)
  exact ⟨restore_scale mp ep nz (A i).hi near.le v b,
    restore_scale mp ep nz (A i).hi near.le d (norm_one.trans_le m)⟩

end MandelbrotArea.Periods.Stationary.Focus
