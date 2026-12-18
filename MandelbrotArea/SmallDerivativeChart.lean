module

public import MandelbrotArea.DeepTrap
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
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Turning the orbit bound into a multiplier estimate at any parameter
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

public theorem small_chart (m : dyn c n ≠ 0) (z : critical n c ≠ 0)
    (u : ∀ i < n, 1 ≤ C * ‖critical i c‖ * ‖dyn c n‖)
    (k : 0 < C) (e : 1000*C*‖dyn c (n+1)‖ ≤ 1)
    (j : 64*‖dyn c (n+1)‖ ≤ 1) :
    ∃ H : ↑components, period H = n+1 ∧
      ∃ w, ‖w‖ ≤ 6*‖dyn c (n+1)‖ ∧ Dirichlet.g H w = c := by
  let B := ‖critical n c‖
  let A := ‖dyn c n‖
  have b : 0 < B := norm_pos_iff.mpr z
  have a : 0 < A := norm_pos_iff.mpr m
  have l : ‖dyn c (n+1)‖ = 2*B*A := by
    rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  rw [l] at e j ⊢
  have d : DeepLanding c n (B/A) B := by
    refine ⟨by positivity,b,div_mul_cancel₀ _ a.ne',le_rfl,?_⟩
    intro i t
    apply le_of_mul_le_mul_left _ (mul_pos k a)
    have h : 1 ≤ C * ‖critical i c‖ * A := u i t
    linarith only [h,e,mul_pos (mul_pos k b) a]
  have y : 9*B^2 < B/A := by
    rw [lt_div_iff₀ a]
    linarith only [mul_le_mul_of_nonneg_right j b.le,b]
  rw [show 6*(2*B*A) = 12*B*‖dyn c n‖ by unfold A; ring]
  exact d.chart y

public theorem small_center (s : c ∉ attracting) (m : dyn x n ≠ 0)
    (z : critical n x ≠ 0)
    (u : ∀ i < n, 1 ≤ C * ‖critical i x‖ * ‖dyn x n‖)
    (k : 0 < C) (e : 1000*C*‖dyn x (n+1)‖ ≤ 1)
    (j : 192*‖dyn x (n+1)‖ ≤ 1) :
    ∃ H : ↑components, period H = n+1 ∧
      dist x (central H).val ≤ 96 * dist c (central H).val * ‖dyn x (n+1)‖ ∧
      dist c (central H).val ≤ 2 * dist x c := by
  obtain ⟨H,p,w,v,d⟩ := small_chart m z u k e (by linarith only [j])
  have t := disk_increment s H (show ‖w‖ ≤ 1/2 by linarith only [j,v])
  rw [d] at t
  have a : dist x (central H).val ≤ 96 * dist c (central H).val * ‖dyn x (n+1)‖ := by
    linarith only [t,mul_le_mul_of_nonneg_left v (dist_nonneg (x:=c) (y:=(central H).val))]
  refine ⟨H,p,a,?_⟩
  linarith only [a,mul_le_mul_of_nonneg_left j (dist_nonneg (x:=c) (y:=(central H).val)),
    dist_triangle_left c (central H).val x,dist_comm c x,dist_comm (central H).val x]

end
end MandelbrotArea.Periods.Renorm.Visits
