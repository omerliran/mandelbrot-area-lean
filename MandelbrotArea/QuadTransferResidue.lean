module

public import MandelbrotArea.QuadTransferTransport
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# The regular part at zero and decay of the terminal defect
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

public lemma defect_bound (h : 2 * ‖u‖ ≤ ‖z‖) :
    ‖defect u z‖ * ‖z‖^3 ≤ 16 * ‖u‖ := by
  by_cases e : z = 0
  · simp [e]
  have p := norm_pos_iff.mpr e
  have a : ‖z‖ ≤ 2*‖z-u‖ := by linarith only [h,norm_sub_norm_le z u]
  have v : 0 < ‖z-u‖ := by linarith only [p,a]
  have t := norm_sub_le (2*u) (3*z)
  rw [norm_mul,norm_mul,Complex.norm_two,Complex.norm_ofNat] at t
  have w : ‖2*u-3*z‖ ≤ 4*‖z‖ := by linarith only [t,h]
  rw [defect,norm_div,norm_mul,norm_mul,norm_pow,norm_pow,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have y := pow_le_pow_left₀ p.le a 2
  calc
    _ ≤ ‖u‖*(4*‖z‖)*‖z‖^3 := by gcongr
    _ = 4*‖u‖*‖z‖^2*‖z‖^2 := by ring
    _ ≤ 4*‖u‖*‖z‖^2*(2*‖z-u‖)^2 := by gcongr
    _ = _ := by ring

namespace Chain
variable (h : Chain c n b)
include h

public theorem origin :
    background c n b 0 = 2 * (b 0 - mass b n) := by
  have e (i) (l : i ∈ Finset.range n) : pole (critical i c) (b i) 0 = -2*b (i+1) := by
    have y := Finset.mem_range.mp l
    have p := regular_point h.regular y.le
    rw [pole,h.step i y,zero_sub]
    field_simp
    ring
  unfold background differential
  rw [Finset.sum_congr rfl e,← Finset.mul_sum,mass,Finset.sum_range_succ']
  ring

public lemma stationary_identity (y : deriv (model n) c = 0)
    (r : z ≠ 0) (s : quad c z ≠ 0) (v : quad c z ≠ critical n c)
    (t : ∀ i < n, quad c z ≠ critical (i+1) c) :
    form c n b z + form c n b (-z) =
    (2*z)^2 * (form c n b (quad c z) - defect (critical n c) (quad c z)) := by
  rw [h.transport r s v t,h.stationary.mp y,zero_mul,sub_zero]

end Chain

public lemma holomorphic (a : ∀ i < n, R ≤ ‖critical i c‖) :
    AnalyticOnNhd ℂ (background c n b) (ball 0 R) := by
  intro z t
  unfold background differential
  refine Finset.analyticAt_fun_sum (f:=fun i ↦ pole (critical i c) (b i)) (Finset.range n) fun i l ↦ ?_
  have u : z - critical i c ≠ 0 :=
    sub_ne_zero.mpr (fun e ↦ (a i (Finset.mem_range.mp l)).not_gt
      (e ▸ mem_ball_zero_iff.mp t))
  unfold pole
  exact (analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow _) (pow_ne_zero _ u)).add
    (analyticAt_const.div (analyticAt_id.sub analyticAt_const) u)

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
