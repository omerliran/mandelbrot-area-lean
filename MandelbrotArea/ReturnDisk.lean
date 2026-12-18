module

public import MandelbrotArea.Link
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameter disks from normalized dynamical returns

We only need a bound on values of an iterate on a product of two disks.
The estimate does not assume univalence, a bound on a parameter derivative,
a lower bound on a multiplier, or any information about component areas.
-/

open Filter Metric Function Set MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

/-- Critical return of length n+1, centered at a. The parameter and dynamical
radii can be chosen independently. The intermediate iterates are unrestricted. -/
@[expose] public def ReturnBound (a : ℂ) (n : ℕ) (D r K : ℝ) : Prop :=
  critical n a = 0 ∧ 0 < D ∧ 0 < r ∧ 1 ≤ K ∧
    ∀ w ∈ ball a D, ∀ z ∈ ball (0:ℂ) r, ‖(quad w)^[n+1] z‖ ≤ K*r

private lemma after_critical {w : ℂ} {n : ℕ} {r K : ℝ}
    (bd : ∀ z ∈ ball (0:ℂ) r, ‖(quad w)^[n+1] z‖ ≤ K*r) (hr : 0 < r) :
    ∀ u ∈ ball w (r^2), ‖(quad w)^[n] u‖ ≤ K*r := by
  intro u hu
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (u-w) (by decide : 0 < (2:ℕ))
  have sm : z ∈ ball (0:ℂ) r := by
    rw [mem_ball,dist_zero_right]
    rw [mem_ball,dist_eq_norm,← hz,norm_pow] at hu
    nlinarith
  have e : quad w z = u := by rw [quad,hz,sub_add_cancel]
  simpa only [iterate_succ_apply,e] using bd z sm

private lemma secant_small {w u v : ℂ} {n : ℕ} {r K : ℝ} (hr : 0 < r)
    (bd : ∀ z ∈ ball w (r^2), ‖(quad w)^[n] z‖ ≤ K*r)
    (hu : dist u w < r^2/4) (hv : dist v w < r^2/4) :
    ‖secant w u v n‖ ≤ 4*K/r := by
  have p : 0 < r^2/2 := by positivity
  have f : Differentiable ℂ (quad w) := fun z ↦ (quad_deriv w z).differentiableAt
  have d := (f.iterate n).differentiableOn (s := ball v (r^2/2))
  have maps : MapsTo ((quad w)^[n]) (ball v (r^2/2))
      (closedBall ((quad w)^[n] v) (2*(K*r))) := by
    intro z hz
    rw [mem_ball] at hz
    have h := bd z (mem_ball.mpr (by linarith [dist_triangle z v w]))
    have t := bd v (mem_ball.mpr (by linarith))
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [show 4*K/r = 2*(K*r)/(r^2/2) by field_simp; ring]
  by_cases e : u = v
  · rw [e,secant_diag,← (state w v n).2.deriv]
    exact Complex.norm_deriv_le_div_of_mapsTo_ball d maps p
  · have uv : u ∈ ball v (r^2/2) := mem_ball.mpr (by linarith [dist_triangle u w v,dist_comm w v])
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball d maps uv
    rw [distance_eq] at h
    exact le_of_mul_le_mul_right h (dist_pos.mpr e)

public theorem flat_of_return_bound {w : ℂ} {n : ℕ} {r K : ℝ} (hr : 0 < r)
    (hK : 1 ≤ K) (bd : ∀ z ∈ ball (0:ℂ) r, ‖(quad w)^[n+1] z‖ ≤ K*r) :
    FlatReturn w n (r/(16*K)) := by
  have pk := zero_lt_one.trans_le hK
  have near (z : ℂ) (hz : ‖z‖ ≤ r/(16*K)) : dist (quad w z) w < r^2/4 := by
    have l : ‖z‖ < r/2 := hz.trans_lt (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
    rw [dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
    nlinarith [norm_nonneg z]
  intro x hx y hy
  have b := secant_small hr (after_critical bd hr) (near x hx) (near y hy)
  apply (mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ 4*(r/(16*K)))).trans
  field_simp
  all_goals norm_num

public theorem ReturnBound.disk {a : ℂ} {n : ℕ} {D r K : ℝ} (h : ReturnBound a n D r K) :
    closedBall a (D/(64*K^2)) ⊆ test (n+1) := by
  obtain ⟨zero,hD,hr,hK,bd⟩ := h
  have pk := zero_lt_one.trans_le hK
  have good : RegularReturn a n D (16*K^2) (r/(16*K)) := by
    refine ⟨zero,by positivity,fun w hw ↦ ⟨flat_of_return_bound hr hK (bd w hw),?_⟩⟩
    rw [← zero_start,show 16*K^2*(r/(16*K)) = K*r by field_simp]
    exact bd w hw 0 (mem_ball_self hr)
  rw [show 64*K^2 = 4*(16*K^2) by ring]
  exact attracting_disk hD (by nlinarith) good

end
end MandelbrotArea.Periods
