module

public import MandelbrotArea.SummableTransversality
public import MandelbrotArea.CollisionGrowth
public import MandelbrotArea.DeepReturn
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Growth in the parameter plane

Summable nonzero inverse derivatives force the parameter
derivatives to tend to infinity. The two derivatives have an
asymptotically constant nonzero complex ratio.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

open Renorm

@[expose] public def response (c : ℂ) (n : ℕ) := (1+‖deriv (critical n) c‖)⁻¹

public lemma response_pos (c : ℂ) (n : ℕ) : 0 < response c n := by
  unfold response
  positivity

public structure Regular (c : ℂ) : Prop where
  inside : c ∈ M
  no_zero : ∀ n, dyn c n ≠ 0
  converges : Summable (fun n ↦ ‖(dyn c n)⁻¹‖)

namespace Regular
variable (h : Regular c)
include h

public theorem ratio :
    ∃ L : ℂ, L ≠ 0 ∧
      Tendsto (fun n ↦ deriv (critical n) c / dyn c n) atTop (𝓝 L) := by
  refine ⟨_,nonvanish c h.inside h.no_zero h.converges,?_⟩
  simp only [derivative_ratio h.no_zero]
  exact h.converges.of_norm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

public theorem lower :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, A*‖dyn c n‖ ≤ ‖deriv (critical n) c‖ := by
  obtain ⟨L,v,t⟩ := h.ratio
  have p := norm_pos_iff.mpr v
  refine ⟨‖L‖/2,half_pos p,?_⟩
  filter_upwards [t.norm.eventually_const_lt (half_lt_self p)] with n l
  rw [norm_div] at l
  exact ((lt_div_iff₀ (norm_pos_iff.mpr (h.no_zero n))).mp l).le

public theorem comparison : Summable (response c) := by
  obtain ⟨A,p,b⟩ := h.lower
  refine Summable.of_norm_bounded_eventually (h.converges.div_const A) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [b] with n u
  rw [Real.norm_of_nonneg (response_pos c n).le,response,norm_inv,div_eq_mul_inv,
    ← mul_inv, mul_comm ‖dyn c n‖]
  exact inv_anti₀ (mul_pos p (norm_pos_iff.mpr (h.no_zero n))) (by linarith)

public theorem grows : Tendsto (fun n ↦ ‖deriv (critical n) c‖) atTop atTop := by
  have t := h.comparison.tendsto_atTop_zero
  apply Filter.tendsto_atTop.mpr
  intro r
  have a : 0 < 1+max r 0 := by positivity
  filter_upwards [t.eventually_lt_const (inv_pos.mpr a)] with n u
  rw [response,inv_lt_inv₀ (by positivity) a] at u
  linarith [le_max_left r 0]

public theorem boundary : c ∈ frontier M := by
  refine ⟨subset_closure h.inside,fun i ↦ ?_⟩
  obtain ⟨R,p,l⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp i)
  obtain ⟨n,t⟩ := (h.grows.eventually (eventually_gt_atTop (4/R))).exists
  exact (CenterCount.interior_cap l p n).not_gt t

end Regular

end
end MandelbrotArea.Periods.SummableOrbit
