module

public import MandelbrotArea.SurgeryFlowBounds
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A telescoping lower estimate for one full return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Flow

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}


@[expose] public def step (f : ℂ → ℂ) (z : ℂ) := (f z)^2

public lemma squash (v : ‖z‖ < 1) :
    gain (fun x : ℂ ↦ x^2) z = 2*‖z‖/(1+‖z‖^2) := by
  have y := mem_ball_zero_iff.mp (disk_square (mem_ball_zero_iff.mpr v))
  rw [gain,(hasDerivAt_pow 2 z).deriv,
    div_eq_div_iff (positive y).ne' (by positivity),room,room]
  norm_num [norm_mul,norm_pow]
  ring

public lemma square_log (b : 1/12 ≤ t) :
    -Real.log (2*t/(1+t^2)) ≤ 6*(1-t)^2 := by
  have p : 0 < t := by linarith only [b]
  have h := Real.log_le_sub_one_of_pos (show 0 < (2*t/(1+t^2))⁻¹ by positivity)
  rw [Real.log_inv,inv_div] at h
  refine h.trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (1-t))]

namespace Model

variable (d : Model c p n U W φ ψ f w)
include d

public lemma step_gain (e : Core w z) :
    gain (Flow.step f) z = (2*‖f z‖/(1+‖f z‖^2)) * gain f z := by
  have y := mem_ball_zero_iff.mpr e.disk
  have p := mem_ball_zero_iff.mp (d.maps y)
  change gain ((fun x : ℂ ↦ x^2) ∘ f) z = _
  rw [chain (f:=fun x : ℂ ↦ x^2) (analyticAt_id.pow 2) (d.analytic _ y) p,squash p]

public lemma step_pos (e : Core w z) : 0 < gain (Flow.step f) z := by
  have t := d.gain_pos e
  have u : 0 < ‖f z‖ := by linarith only [(d.f_bounds e).1]
  rw [d.step_gain e]
  positivity

public theorem step_log (e : Core w z) :
    -Real.log (gain (Flow.step f) z) ≤ 25*(1-‖mulAt c p (n+1)‖) +
      48*(Real.log (gap (w^2) (Flow.step f z)) - Real.log (gap (w^2) z)) := by
  have h := d.f_bounds e
  have u : 0 < ‖f z‖ := by linarith only [h.1]
  rw [d.step_gain e,Real.log_mul (by positivity) (d.gain_pos e).ne',Flow.step]
  linarith only [d.gain_log e,square_log h.1,h.2]

end Model

end Flow

end
end MandelbrotArea.Periods.Surgery
