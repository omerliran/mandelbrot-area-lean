module

public import MandelbrotArea.StationaryPhaseDisk
import MandelbrotArea.StationaryPeriodMean
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control of a periodic variation at the ends

At a given center, one lower bound for the base coefficient applies
to all quarter disks centered within distance three. The phase bound
on each such disk controls the defect of the quotient. Its period
mean then bounds the variation at the original center.
-/

open Set Metric MeasureTheory
open scoped Real

namespace MandelbrotArea.Periods.Stationary

/-- Uniformly small phase integrals on the two ends give a bound by
the base coefficient plus an arbitrarily small additive error. -/
public theorem end_control {q S : ℂ → ℂ} {θ : ℂ} {R K : ℝ}
    (aq : AnalyticOnNhd ℂ q {z : ℂ | R < |z.im|}) (ent : Differentiable ℂ S)
    (unit : ‖θ‖ = 1) (kp : 1 ≤ K)
    (bounds : ∀ x : ℂ, R < |x.im| → q x ≠ 0 ∧
      ∀ y ∈ closedBall x 4, ‖q x‖ ≤ K * ‖q y‖)
    (pq : ∀ z : ℂ, R < |z.im| → q (z + 1) = q z) (ps : Function.Periodic S 1)
    (tail : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ x : ℂ, M < |x.im| →
      (∫ z in closedBall x (1/4), phase θ (S z) (q z)) ≤ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ x : ℂ, M < |x.im| →
      ‖S x‖ ≤ C * ‖q x‖ + ε := by
  let F := fun z ↦ θ * S z / q z
  have an : AnalyticOnNhd ℂ F {z : ℂ | R < |z.im|} := fun z hz ↦
    (analyticAt_const.mul (ent.analyticAt z)).div (aq z hz) (bounds z hz).1
  have per (z : ℂ) (hz : R < |z.im|) : F (z+1) = F z := by
    rw [show F (z+1) = θ * S (z+1) / q (z+1) from rfl,ps z,pq z hz]
  obtain ⟨G,gp,mean⟩ := period_mean an per
  refine ⟨4*G+1,by positivity,?_⟩
  intro ε ep
  have k : 0 < K := zero_lt_one.trans_le kp
  obtain ⟨M,small⟩ := tail (ε*π/(64*K)) (by positivity)
  refine ⟨max R M + 4,fun x hx ↦ ?_⟩
  have safe (z) (hz : z ∈ closedBall x 4) : max R M < |z.im| := by
    have loss : |x.im| - |z.im| ≤ dist z x := by
      rw [dist_comm,dist_eq_norm]
      exact (abs_sub_abs_le_abs_sub x.im z.im).trans (Complex.abs_im_le_norm (x-z))
    linarith only [loss,mem_closedBall.mp hz,hx]
  have xr : R + 3 ≤ |x.im| := by linarith only [hx,le_max_left R M]
  obtain ⟨nz,ratio⟩ := bounds x (by linarith only [xr])
  have p := norm_pos_iff.mpr nz
  have low (z) (hz : z ∈ closedBall x 4) : ‖q x‖/K ≤ ‖q z‖ := by
    rw [div_le_iff₀ k,mul_comm]
    exact ratio z hz
  let B := (ε*π/(64*K)) / ((‖q x‖/K)*π*(1/4)^2)
  have gap (y) (hy : y ∈ closedBall x 3) : ‖F y‖ - (F y).re ≤ B := by
    have sub : closedBall y (1/4) ⊆ closedBall x 4 :=
      closedBall_subset_closedBall' (by linarith only [mem_closedBall.mp hy])
    have up := safe y (sub (mem_closedBall_self (by norm_num)))
    exact phase_disk unit (by norm_num) (div_pos p k) ent
      (aq.mono fun z hz ↦ (le_max_left _ _).trans_lt (safe z (sub hz)))
      (fun z hz ↦ low z (sub hz)) (small y ((le_max_right _ _).trans_lt up))
  have h := mean x xr B gap
  unfold F at h
  rw [norm_div,norm_mul,unit,one_mul,div_le_iff₀ p] at h
  have cancel : 4*B*‖q x‖ = ε := by
    unfold B
    have pp := Real.pi_pos
    field_simp
    ring
  linarith only [h,cancel,p]

end MandelbrotArea.Periods.Stationary
