module

public import MandelbrotArea.PassageCenter
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Analytic.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Phase derivative and the vertical Taylor remainder

The derivative at zero is nonzero because the forward iterate is
a left inverse. Schwarz twice yields an explicit quadratic error.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


open NeutralCycle
variable {c p z v x w : ℂ} {q m i n : ℕ} {r d R k : ℝ}

variable {G H : ℂ × ℂ → ℂ} {b : ℂ → ℂ} {A : ℝ}
variable {D a ρ τ s u y : ℂ} {B : ℝ}

namespace Tube
variable (h : Tube c D r d B H m)
include h

public lemma phase_slope (l : dist a c ≤ r) : deriv (fun z ↦ H (a,z)) 0 ≠ 0 := by
  let g := fun z ↦ H (a,z)
  have p : HasDerivAt g (deriv g 0) 0 :=
    (h.upright l (by rw [norm_zero]; exact h.radius)).differentiableAt.hasDerivAt
  have t : id =ᶠ[𝓝 (0:ℂ)] (quad a)^[m] ∘ g := by
    filter_upwards [ball_mem_nhds _ h.radius] with z hz
    exact (h.back _ _ (h.margin l) (mem_ball_zero_iff.mp hz)).value.symm
  have v := (((state a (g 0) m).2.comp 0 p).congr_of_eventuallyEq t).unique (hasDerivAt_id _)
  exact fun e ↦ zero_ne_one ((mul_zero _).symm.trans ((congrArg (_ * ·) e.symm).trans v))

public lemma slope_estimate (l : dist a c ≤ r) (k : ‖z‖ < r) :
    ‖dslope (fun z ↦ H (a,z)) 0 z‖ ≤ B/r :=
  Complex.norm_dslope_le_div_of_mapsTo_ball
    (fun x hx ↦ (h.upright l (mem_ball_zero_iff.mp hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ mem_closedBall.mpr (by rw [dist_eq_norm]
                                       exact h.vertical _ _ l (mem_ball_zero_iff.mp hx)))
    (mem_ball_zero_iff.mpr k)

public lemma speed (l : dist a c ≤ r) : ‖deriv (fun z ↦ H (a,z)) 0‖ ≤ B/r := by
  simpa only [dslope_same] using h.slope_estimate l (z := 0) (by rw [norm_zero]; exact h.radius)

public theorem quadratic (l : dist a c ≤ r) (k : ‖z‖ < r) :
    ‖H (a,z) - H (a,0) - deriv (fun x ↦ H (a,x)) 0 * z‖ ≤ ‖z‖^2/5000000 := by
  let g := fun z ↦ H (a,z)
  have n : MapsTo (dslope g 0) (ball 0 r) (closedBall (dslope g 0 0) (2*B/r)) := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (h.slope_estimate l (mem_ball_zero_iff.mp hx))
      (h.slope_estimate l (mem_ball_zero_iff.mp (mem_ball_self h.radius)))).trans_eq (by ring))
  have w := Complex.dist_le_div_mul_dist_of_mapsTo_ball (fun x hx ↦
    (h.upright l (mem_ball_zero_iff.mp hx)).dslope.differentiableAt.differentiableWithinAt)
    n (mem_ball_zero_iff.mpr k)
  rw [dist_eq_norm,dslope_same,dist_zero_right] at w
  have y := sub_smul_dslope g 0 z
  rw [sub_zero,smul_eq_mul] at y
  change ‖g z - g 0 - deriv g 0 * z‖ ≤ _
  rw [← y,mul_comm (deriv g 0),← mul_sub,norm_mul]
  have v := h.radius
  have x : 2*B/r/r ≤ 1/5000000 := by
    rw [div_le_iff₀ v,div_le_iff₀ v]
    linarith [h.small]
  exact (mul_le_mul_of_nonneg_left
    (w.trans (mul_le_mul_of_nonneg_right x (norm_nonneg z))) (norm_nonneg z)).trans_eq (by ring)

end Tube

end
end MandelbrotArea.Periods.Renorm.Landing
