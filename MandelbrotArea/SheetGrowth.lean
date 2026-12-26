module

public import MandelbrotArea.SheetBasis
import MandelbrotArea.PerturbRadius
import MandelbrotArea.KoebeGrowth
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform growth on a multiplier sheet

Exclusion of the inner parameter disk yields a lower bound for the
divided difference on the outer annulus. Inside the multiplier disk
Koebe gives the same bound. Logarithmic Harnack then bounds growth
in units of the conformal radius on a common smaller disk.
-/

open Set Filter Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Sheets
noncomputable section

variable {U : ↑components} {F : ℂ → ℂ} {R : ℝ}

private lemma slope_distance (h : Sheet U R F) (w : ℂ) :
    dist (F w) (central U).val = ‖w‖ * ‖dslope F 0 w‖ := by
  have e : F 0 = (central U).val :=
    (h.agrees (mem_ball_self one_pos)).trans (inverseBranch (central U)).center
  rw [dist_eq_norm,← e,← sub_smul_dslope,sub_zero,norm_smul]

private lemma slope_center (h : Sheet U R F) :
    32 * jac U * ‖dslope F 0 0‖ = 32 := by
  have e : F =ᶠ[𝓝 0] Dirichlet.g U :=
    (isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono (fun _ m ↦ h.agrees m)
  rw [dslope_same,e.deriv_eq,mul_assoc,Perturbation.Atlas.deriv_id,mul_one]

private lemma slope_floor (h : Sheet U R F) (two : R ≤ 2)
    (gap : ∀ w ∈ ball (0:ℂ) R, 1 ≤ ‖w‖ → 1/(8*jac U) ≤ dist (F w) (central U).val)
    (w : ℂ) (hw : w ∈ ball (0:ℂ) R) : 1 < 32 * jac U * ‖dslope F 0 w‖ := by
  by_cases z : w = 0
  · rw [z,slope_center h]
    norm_num
  have p := norm_pos_iff.mpr z
  apply lt_of_mul_lt_mul_left _ p.le
  rcases lt_or_ge ‖w‖ 1 with i|o
  · have k : ‖w‖ * ‖deriv (Dirichlet.g U) 0‖ / 4 ≤ dist (F w) (central U).val := by
      have e : Dirichlet.g U 0 = (central U).val := (inverseBranch (central U)).center
      rw [dist_eq_norm,h.agrees (mem_ball_zero_iff.mpr i),← e]
      exact Univalent.lower (inverseBranch (central U)).analytic
        (inverseBranch (central U)).injective i
    have b := mul_le_mul_of_nonneg_left k (jac_pos U).le
    rw [← mul_div_assoc,mul_left_comm (jac U) ‖w‖,Perturbation.Atlas.deriv_id,
      mul_one,slope_distance h] at b
    linarith only [b,p]
  · have b := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 8) (jac_pos U))).mp (gap w hw o)
    rw [slope_distance h] at b
    linarith only [b,mem_ball_zero_iff.mp hw,two]

private lemma log_upper {f : ℂ → ℂ} {K θ : ℝ}
    (a : AnalyticOnNhd ℂ f (ball 0 R)) (rp : 0 < R) (kp : 0 < K)
    (floor : ∀ w ∈ ball (0:ℂ) R, 1 < K * ‖f w‖)
    (start : K * ‖f 0‖ = 32) (lt : θ < 1) {w : ℂ} (small : ‖w‖/R ≤ θ) :
    K * ‖f w‖ ≤ Real.exp ((1+θ)*Real.log 32/(1-θ)) := by
  let g := fun v : ℂ ↦ f ((R:ℂ)*v)
  have inside (v : ℂ) (m : v ∈ ball (0:ℂ) 1) : (R:ℂ)*v ∈ ball (0:ℂ) R := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg rp.le]
    exact mul_lt_of_lt_one_right rp (mem_ball_zero_iff.mp m)
  have analytic : AnalyticOnNhd ℂ g (ball 0 1) := fun v m ↦
    (a _ (inside v m)).comp_of_eq (analyticAt_const.fun_mul analyticAt_id) rfl
  have large (v : ℂ) (m : v ∈ ball (0:ℂ) 1) : 1 < K * ‖g v‖ := floor _ (inside v m)
  let v := w/(R:ℂ)
  have b : ‖v‖ ≤ θ := by
    rwa [show v = w/(R:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg rp.le]
  have l := b.trans_lt lt
  have e : g v = f w := by
    dsimp [g,v]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr rp.ne')]
  have h := (Perturbation.log_estimate analytic kp large l).1
  have t := large v (mem_ball_zero_iff.mpr l)
  rw [e] at t h
  rw [show g 0 = f 0 by simp [g],start] at h
  rw [← Real.log_le_iff_le_exp (one_pos.trans t),le_div_iff₀ (sub_pos.mpr lt),mul_comm]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left b 1) (Real.log_nonneg t.le)).trans
    (h.trans (mul_le_mul_of_nonneg_right (add_le_add_right b 1)
      (Real.log_nonneg (by norm_num))))

/-- The outer omission bound controls the entire sheet on a smaller disk,
in units of the conformal radius at its center. -/
public theorem growth {R : ℝ} (one : 1 < R) (two : R ≤ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ {U : ↑components} {F : ℂ → ℂ}, Sheet U R F →
      (∀ w ∈ ball (0:ℂ) R, 1 ≤ ‖w‖ → 1/(8*jac U) ≤ dist (F w) (central U).val) →
      ∀ w : ℂ, ‖w‖ ≤ (1+R)/2 → dist (F w) (central U).val ≤ D*(1/jac U) := by
  have rp := one_pos.trans one
  let θ := ((1+R)/2)/R
  have lt : θ < 1 := (div_lt_one rp).mpr (by linarith only [one])
  refine ⟨Real.exp ((1+θ)*Real.log 32/(1-θ)),Real.exp_pos _,?_⟩
  intro U F h gap w hw
  have a : AnalyticOnNhd ℂ (dslope F 0) (ball 0 R) := fun v m ↦ (h.analytic v m).dslope
  have b := log_upper a rp (mul_pos (by norm_num : (0:ℝ) < 32) (jac_pos U))
    (slope_floor h two gap) (slope_center h) lt (div_le_div_of_nonneg_right hw rp.le)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (jac_pos U),slope_distance h]
  calc
    ‖w‖ * ‖dslope F 0 w‖ * jac U = ‖w‖ * (‖dslope F 0 w‖ * jac U) := mul_assoc _ _ _
    _ ≤ 32 * (‖dslope F 0 w‖ * jac U) := mul_le_mul_of_nonneg_right
      (by linarith only [hw,two]) (mul_nonneg (norm_nonneg _) (jac_pos U).le)
    _ = 32 * jac U * ‖dslope F 0 w‖ := by ring
    _ ≤ _ := b

end
end MandelbrotArea.Periods.Sheets
