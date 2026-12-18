module

public import MandelbrotArea.PerturbWide
public import MandelbrotArea.DiskAttraction
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# No very small derivative when the target disk is large
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

open Renorm Renorm.Contraction.Carve

namespace Wide
variable {U₀ V₀ : Set ℂ} {φ ψ : ℂ → ℂ} (h : Wide x n U₀ V₀ φ ψ)
include h

public theorem floor : 1 ≤ 64*‖critical n x‖*‖dyn x n‖ := by
  by_contra! y
  let α := ‖critical n x‖ / (4*‖deriv ψ 0‖)
  have a := h.toCharts.target_pos
  have d := h.pos
  have m : α*(4*‖deriv ψ 0‖) = ‖critical n x‖ := div_mul_cancel₀ _ (by positivity)
  have r : 8*α < 1 := by
    unfold α
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [d,h.ratio]
  have b : ball (0:ℂ) α ⊆ disk := ball_subset_ball (by linarith)
  have l : 4*‖critical n x‖^2 < α * ‖deriv (tailChart x n U₀ ψ) 0‖ / 4 := by
    have t := congrArg norm h.toCharts.tail_deriv
    rw [norm_mul] at t
    apply lt_of_mul_lt_mul_right _ (norm_nonneg (dyn x n))
    rw [div_mul_eq_mul_div,mul_comm (α*_ : ℝ) ‖dyn x n‖,
      mul_left_comm ‖dyn x n‖,t]
    linarith only [m,mul_lt_mul_of_pos_right y d]
  apply h.infinite.exceptional_mem.2
  apply mem_iUnion.mpr
  refine ⟨n+1,Visits.disk_attracts (z:=x) (R:=4*‖critical n x‖^2)
    (r:=(3/2*‖critical n x‖)^2) (by positivity) (by nlinarith) ?_⟩
  intro z hz
  have v := koebe_quarter' (h.toCharts.tail_analytic.mono b) (h.toCharts.tail_inj.mono b)
  rw [h.toCharts.tail_zero] at v
  obtain ⟨w,k,rfl⟩ := v (ball_subset_ball l.le hz)
  have j : 8*dist w 0 < 1 := (mul_lt_mul_of_pos_left (mem_ball.mp k) (by norm_num)).trans r
  have t := (Visits.physical_growth h.toCharts.target.analytic h.toCharts.target.bij.injOn j).1
  have u : ‖ψ w‖ ≤ 3/2*‖critical n x‖ := by
    rw [h.toCharts.value] at t
    have o := dist_triangle (ψ w) (critical n x) 0
    rw [dist_zero_right,dist_zero_right] at o
    linarith only [o,t,m,mul_lt_mul_of_pos_right (mem_ball.mp k) a]
  rw [iterate_succ_apply',h.toCharts.tail_equation (b k),mem_closedBall,dist_eq_norm,
    quad,add_sub_cancel_right,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) u 2

end Wide

end
end MandelbrotArea.Periods.Perturbation
