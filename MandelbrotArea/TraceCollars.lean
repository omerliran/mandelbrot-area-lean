module

public import MandelbrotArea.TraceAssembly
public import MandelbrotArea.AnalyticCollar
public import MandelbrotArea.Residual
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Finite collections of component kernels vanish at every strictly repelling parameter
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


public lemma coeff_sum (v : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    HasSum (coeff f) (f 1) := by
  have s : closedBall (0:ℂ) 1 ⊆ interior {z | AnalyticAt ℂ f z} := by
    intro z b
    exact mem_interior_iff_mem_nhds.mpr (v z b).eventually_analyticAt
  obtain ⟨ε,u,t⟩ := (isCompact_closedBall _ _).exists_thickening_subset_open isOpen_interior s
  rw [thickening_closedBall u zero_le_one] at t
  have w : AnalyticOnNhd ℂ f (ball 0 (ε+1)) := fun _ b ↦ (t.trans interior_subset) b
  refine (Complex.hasSum_taylorSeries_on_ball w.differentiableOn
    (mem_ball_zero_iff.mpr (show ‖(1:ℂ)‖ < ε+1 by simpa))).congr_fun (fun i ↦ ?_)
  simp [coeff,div_eq_mul_inv,mul_comm]

public lemma cauchy_analytic (v : Repelling c) (U : ↑components) :
    AnalyticOnNhd ℂ (fun z ↦ (c-Arc.extended U z)⁻¹ * deriv (Arc.extended U) z)
      (closedBall 0 1) := by
  intro z b
  have s := Collar.spec U
  have m := closedBall_subset_closedBall (le_add_of_nonneg_right s.pos.le) b
  have t := s.analytic z m
  refine ((analyticAt_const.fun_sub t).fun_inv ?_).fun_mul t.deriv
  rw [sub_ne_zero]
  intro e
  obtain ⟨y,h⟩ := s.equation _ m
  rw [← e,cycleSystem,Prod.mk.injEq,sub_eq_zero] at h
  have a := v _ (Nat.succ_pos _) y h.1
  exact a.not_ge (h.2.symm ▸ mem_closedBall_zero_iff.mp b)

public lemma restrict_center (a : ↑centers) :
    Arc.extended (componentOf a) =ᶠ[𝓝 0] (inverseBranch a).g := by
  have u : central (componentOf a) = a := center_bijection.injective (central_spec _)
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with x t
  rw [Arc.restrict _ t,Dirichlet.g,u]

public lemma kernel_vanish (v : Repelling c) (a : ↑centers) :
    Tendsto (fun i ↦ kernel i a (fun z ↦ (c-z)⁻¹)) atTop (𝓝 0) := by
  have z := restrict_center a
  have h : HasSum (coeff (fun w ↦ (c-(inverseBranch a).g w)⁻¹ * deriv (inverseBranch a).g w))
      ((c-Arc.extended (componentOf a) 1)⁻¹ * deriv (Arc.extended (componentOf a)) 1) := by
    refine (coeff_sum (cauchy_analytic v (componentOf a))).congr_fun fun i ↦ coeff_congr ?_ i
    filter_upwards [z,z.deriv] with w b e
    rw [b,e]
  have l : Tendsto (fun n : ℕ ↦ (n+1)/duration a) atTop atTop := by
    refine tendsto_atTop.mpr (fun i ↦ ?_)
    filter_upwards [eventually_ge_atTop (i*duration a)] with n b
    exact (Nat.le_div_iff_mul_le (by rw [cycle]; omega)).mpr (by omega)
  have d := h.summable.tendsto_atTop_zero.comp ((tendsto_sub_atTop_nat 1).comp l)
  simpa only [comp_apply,mul_zero,kernel] using d.const_mul (duration a:ℂ)

end
end MandelbrotArea.Periods.Susceptibility
