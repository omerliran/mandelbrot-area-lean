module

public import MandelbrotArea.PhysicalGrowth
import MandelbrotArea.FaberPullStretch
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The normalized pullback at the origin

Dividing by the analytic slope removes the apparent singularity at zero.
Lower growth keeps that denominator bounded away from zero on the inner
disk, where the derivative and the image also have uniform bounds.
-/

open Set Function Metric

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {H T : ℂ → ℂ} {w : ℂ}

/-- The pullback of a quadratic differential after removing its double pole. -/
@[expose] public def weighted (H T : ℂ → ℂ) (w : ℂ) :=
  (deriv T w / dslope T 0 w)^2 * H (T w)

public lemma weighted_eq (H : ℂ → ℂ) (fix : T 0 = 0) (ne : w ≠ 0) :
    weighted H T w = (w * deriv T w / T w)^2 * H (T w) := by
  rw [weighted,dslope_of_ne _ ne,slope_def_field,fix,sub_zero,sub_zero,
    div_div_eq_mul_div,mul_comm (deriv T w)]

public lemma weighted_zero (H : ℂ → ℂ) (fix : T 0 = 0) (lo : 1/4 ≤ ‖deriv T 0‖) :
    weighted H T 0 = H 0 := by
  have nz : deriv T 0 ≠ 0 := norm_pos_iff.mp (by linarith only [lo])
  rw [weighted,dslope_same,div_self nz,one_pow,one_mul,fix]

private lemma slope_bounds (a : AnalyticOnNhd ℂ T (ball 0 (1/16)))
    (i : InjOn T (ball 0 (1/16))) (fix : T 0 = 0)
    (lo : 1/4 ≤ ‖deriv T 0‖) (hi : ‖deriv T 0‖ ≤ 1) (hw : w ∈ ball (0:ℂ) (1/256)) :
    ‖deriv T w‖ ≤ 2 ∧ 1/16 ≤ ‖dslope T 0 w‖ ∧
      ‖w‖/16 ≤ ‖T w‖ ∧ ‖T w‖ ≤ 2*‖w‖ ∧ T w ∈ ball 0 (1/4) := by
  have small := mem_ball_zero_iff.mp hw
  have mem : w ∈ ball (0:ℂ) (1/16) := mem_ball_zero_iff.mpr (by linarith only [small])
  obtain ⟨u,t,atw,n⟩ := Faber.Pull.from_frame mem
  have p : (0:ℝ) < 1/16 := by norm_num
  obtain ⟨an,inj⟩ := Faber.Pull.framed a i p
  have l := Univalent.lower an inj t
  rw [comp_apply,comp_apply,atw,Faber.Pull.frame_norm a p (mem_ball_self one_pos),
    show Faber.Pull.frame 0 (1/16) 0 = 0 by simp [Faber.Pull.frame],
    fix,sub_zero,n,dist_zero_right] at l
  have lower : ‖w‖/16 ≤ ‖T w‖ := by
    linarith only [l,mul_le_mul_of_nonneg_left lo (norm_nonneg w)]
  obtain ⟨m,d⟩ := Renorm.Visits.physical_growth a i
    (show 8 * dist w 0 < 1/16 by rw [dist_zero_right]; linarith only [small])
  rw [fix,dist_zero_right,dist_zero_right] at m
  have upper := m.trans (mul_le_of_le_one_right (by positivity) hi)
  refine ⟨by linarith only [d,hi],?_,lower,upper,
    mem_ball_zero_iff.mpr (by linarith only [upper,small])⟩
  by_cases ne : w = 0
  · rw [ne,dslope_same]
    linarith only [lo]
  rw [dslope_of_ne _ ne,slope_def_field,fix,sub_zero,sub_zero,norm_div,
    le_div_iff₀ (norm_pos_iff.mpr ne)]
  linarith only [lower]

/-- Uniform analytic control, including the removable value at zero. -/
public theorem weighted_control (a : AnalyticOnNhd ℂ T (ball 0 (1/16)))
    (i : InjOn T (ball 0 (1/16))) (fix : T 0 = 0)
    (lo : 1/4 ≤ ‖deriv T 0‖) (hi : ‖deriv T 0‖ ≤ 1)
    (h : AnalyticOnNhd ℂ H (ball 0 (1/4))) (b : ∀ v ∈ ball (0:ℂ) (1/4), ‖H v‖ ≤ 1) :
    AnalyticOnNhd ℂ (weighted H T) (ball 0 (1/256)) ∧
      (∀ w ∈ ball (0:ℂ) (1/256), ‖weighted H T w‖ ≤ 1024) ∧
      ∀ w ∈ ball (0:ℂ) (1/256), ‖w‖/16 ≤ ‖T w‖ ∧ ‖T w‖ ≤ 2*‖w‖ ∧
        T w ∈ ball 0 (1/4) := by
  have sub : ball (0:ℂ) (1/256) ⊆ ball 0 (1/16) := ball_subset_ball (by norm_num)
  refine ⟨?_,?_,fun _ hw ↦ (slope_bounds a i fix lo hi hw).2.2⟩
  · intro w hw
    obtain ⟨_,l,_,_,mem⟩ := slope_bounds a i fix lo hi hw
    have nz : dslope T 0 w ≠ 0 := norm_pos_iff.mp (by linarith only [l])
    have an := a _ (sub hw)
    exact ((an.deriv.div an.dslope nz).fun_pow 2).fun_mul ((h _ mem).comp an)
  intro w hw
  obtain ⟨d,l,_,_,mem⟩ := slope_bounds a i fix lo hi hw
  have t : ‖deriv T w / dslope T 0 w‖ ≤ 32 := by
    rw [norm_div,div_le_iff₀ (by linarith only [l] : 0 < ‖dslope T 0 w‖)]
    linarith only [l,d]
  rw [weighted,norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (sq_nonneg _) (b _ mem)).trans
    ((pow_le_pow_left₀ (norm_nonneg _) t 2).trans_eq (by norm_num))

end
end MandelbrotArea.Periods.Stationary
