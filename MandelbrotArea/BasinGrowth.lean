module

public import MandelbrotArea.BasinLimit
public import MandelbrotArea.ReverseGrowth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Distortion of the two charts about a common marked point

The source contains the target. Comparing conformal radii at the
marked point removes the target derivative from both estimates.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

namespace Pull
variable {φ ψ : ℂ → ℂ} (h : Pull c p n U V φ ψ w)
include h

public lemma source_radius : 0 < ‖deriv φ 0‖ :=
  norm_pos_iff.mpr (h.source.bij.injOn.deriv_ne_zero isOpen_ball
    Charts.center_mem (h.source.analytic _ Charts.center_mem))

public lemma comparison : (1+‖w‖^2)*‖deriv ψ (w^2)‖ ≤ ‖deriv φ w‖ := by
  obtain ⟨f,a,e,t⟩ := rebase h.source h.inside
  obtain ⟨g,b,i,y⟩ := rebase h.target (disk_square h.inside)
  have m := radius_mono b a h.nested ((i.trans h.dst).trans (e.trans h.src).symm)
  rw [y,t,norm_pow] at m
  have v := mem_ball_zero_iff.mp h.inside
  apply (mul_le_mul_iff_right₀ (show 0 < 1-‖w‖^2 by nlinarith [norm_nonneg w])).mp
  linarith

public lemma distortion :
    (1-‖w‖)^4*‖deriv ψ (w^2)‖*(1+‖w‖^2) ≤ (1-‖w‖^2)*‖deriv φ 0‖ := by
  have r := mem_ball_zero_iff.mp h.inside
  have v := (le_div_iff₀ (pow_pos (sub_pos.mpr r) 3)).mp
    (Univalent.derivative_upper h.source.analytic h.source.bij.injOn r)
  have y := h.comparison
  linarith [mul_le_mul_of_nonneg_left y (pow_nonneg (sub_nonneg.mpr r.le) 4),
    mul_le_mul_of_nonneg_left v (sub_nonneg.mpr r.le)]

public lemma target_estimate :
    (1-‖w‖)^4*‖deriv ψ 0‖ ≤ (1+‖w‖^2)^2*‖deriv φ 0‖ := by
  have e := (Univalent.recentered h.target.analytic h.target.bij.injOn
    (mem_ball_zero_iff.mp (disk_square h.inside))).2
  rw [norm_pow] at e
  have l := mem_ball_zero_iff.mp (disk_square h.inside)
  rw [norm_pow] at l
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr l)).mp
  linarith [mul_le_mul_of_nonneg_right e (show 0 ≤ (1-‖w‖)^4 by positivity),
    mul_le_mul_of_nonneg_right h.distortion (sq_nonneg (1+‖w‖^2))]

public lemma offset :
    (1-‖w‖)^4*‖critical n c-p‖ ≤ ‖w‖^2*‖deriv φ 0‖ := by
  have e := (Univalent.recentered h.target.analytic h.target.bij.injOn
    (mem_ball_zero_iff.mp (disk_square h.inside))).1
  rw [norm_pow,h.dst,h.toCharts.value] at e
  have l := mem_ball_zero_iff.mp (disk_square h.inside)
  rw [norm_pow] at l
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr l)).mp
  linarith [mul_le_mul_of_nonneg_right e (show 0 ≤ (1-‖w‖)^4 by positivity),
    mul_le_mul_of_nonneg_right h.distortion (sq_nonneg ‖w‖)]

public lemma critical_estimate :
    (1-‖w‖)^4*‖critical n c‖ ≤ ‖w‖*‖deriv φ 0‖ := by
  have r := mem_ball_zero_iff.mp h.inside
  have g := (le_div_iff₀ (pow_pos (sub_pos.mpr r) 2)).mp
    (Univalent.growth h.source.analytic h.source.bij.injOn r)
  rw [h.src,h.center,sub_zero] at g
  have y := norm_sub_le_norm_sub_add_norm_sub (critical n c) p 0
  rw [sub_zero,sub_zero] at y
  linarith [mul_le_mul_of_nonneg_left y (show 0 ≤ (1-‖w‖)^4 by positivity),
    mul_le_mul_of_nonneg_left g (sq_nonneg (1-‖w‖)),h.offset,
    mul_nonneg (mul_nonneg (sq_nonneg ‖w‖) (sub_nonneg.mpr r.le)) (norm_nonneg (deriv φ 0))]

public lemma dynamic_estimate :
    (1-‖w‖)^4*‖dyn c n‖*‖deriv φ 0‖ ≤ (1+‖w‖^2)^2 := by
  have v := h.target_estimate
  rw [h.toCharts.derivative,norm_mul,norm_pow] at v
  apply (mul_le_mul_iff_left₀ h.source_radius).mp
  linarith

end Pull

end
end MandelbrotArea.Periods.ReturnJet
