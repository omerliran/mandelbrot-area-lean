module

public import MandelbrotArea.BasinPacking
public import MandelbrotArea.LowerGrowth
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
import Ray.Schwarz.SchwarzPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Distortion in the odd source chart

The ordinary growth estimates apply to the intermediate map
in the squared coordinate. The derivative comparison with the
value at the origin recovers one power of the boundary factor.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

variable {φ ψ : ℂ → ℂ}

namespace Pull
variable (h : Pull c p n U V φ ψ w)
include h

public lemma odd_growth (b : z ∈ disk) :
    ‖z‖ * ‖deriv φ 0‖ ≤ (1+‖z‖^2) * ‖φ z‖ ∧
      (1-‖z‖^2) * ‖φ z‖ ≤ ‖z‖ * ‖deriv φ 0‖ := by
  have u := h.toCharts
  have l := mem_ball_zero_iff.mp (disk_square b)
  have d := Univalent.lower_growth u.tail_analytic u.tail_inj l
  have e := Univalent.growth u.tail_analytic u.tail_inj l
  have m := mul_left_cancel₀ u.nonzero (u.tail_deriv.trans u.derivative)
  rw [u.tail_value b,u.tail_zero,quad,add_sub_cancel_right,m,norm_pow,norm_pow,norm_pow] at d e
  rw [norm_pow] at l
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at d
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr l) _)] at e
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_comm ((1+‖z‖^2)^2)]
    exact d
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_comm ((1-‖z‖^2)^2),mul_comm (‖z‖^2)]
    exact e

public lemma odd_chain (b : z ∈ disk) :
    deriv (tailChart c n U ψ) (z^2) * z = φ z * deriv φ z := by
  have u := h.toCharts
  have e : tailChart c n U ψ ∘ (fun z ↦ z^2) =ᶠ[𝓝 z] quad c ∘ φ := by
    filter_upwards [isOpen_ball.mem_nhds b] with y hy using u.tail_value hy
  have t := (u.tail_analytic _ (disk_square b)).differentiableAt.hasDerivAt.comp (h := fun y : ℂ ↦ y^2) z
    ((hasDerivAt_id' z).fun_pow 2)
  have l := (quad_deriv c (φ z)).comp z (h.source.analytic _ b).differentiableAt.hasDerivAt
  have y := t.unique (l.congr_of_eventuallyEq e)
  norm_num at y
  linear_combination y/2

public theorem odd_derivative (b : z ∈ disk) :
    (1-‖z‖^2)*‖deriv φ 0‖ ≤ (1+‖z‖^2)^2*‖deriv φ z‖ := by
  by_cases e : z = 0
  · simp [e]
  have y := mem_ball_zero_iff.mp (disk_square b)
  have l := (Univalent.recentered h.toCharts.tail_analytic h.toCharts.tail_inj y).1
  rw [h.toCharts.tail_value b,h.toCharts.tail_zero,norm_sub_rev,quad,add_sub_cancel_right,
    norm_pow,norm_pow] at l
  have t := congrArg norm (h.odd_chain b)
  rw [norm_mul,norm_mul] at t
  have p : 0 < ‖φ z‖ := norm_pos_iff.mpr fun v ↦ e
    (h.source.bij.injOn b Charts.center_mem (v.trans h.center.symm))
  have q : (1-‖z‖^2)*‖φ z‖ ≤ (1+‖z‖^2)*‖z‖*‖deriv φ z‖ := by
    apply le_of_mul_le_mul_left _ p
    linarith [congrArg (fun x ↦ x*(1+‖z‖^2)*‖z‖) t]
  rw [norm_pow] at y
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr e)
  linarith [mul_le_mul_of_nonneg_left (h.odd_growth b).1 (sub_nonneg.mpr y.le),
    mul_le_mul_of_nonneg_left q (show 0 ≤ 1+‖z‖^2 by positivity)]

end Pull

end
end MandelbrotArea.Periods.ReturnJet
