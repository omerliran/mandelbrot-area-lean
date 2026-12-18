module

public import MandelbrotArea.SummableGrowth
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
# Equivalence of two summability tests

The reverse direction is finite and uses no transversality.
On a tail where the parameter response has sum at most 1/4,
the accumulated dynamical weight can at most double.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

open Renorm Finset

public lemma weight_step (c : ℂ) (i : ℕ) :
    ‖dyn c i‖⁻¹ ≤ 2*Renorm.weights c i*response c i := by
  by_cases e : dyn c i = 0
  · rw [e,norm_zero,inv_zero]
    exact mul_nonneg (by have := weights_pos c i; positivity) (response_pos _ _).le
  have p := norm_pos_iff.mpr e
  have l : ‖dyn c i‖⁻¹ ≤ Renorm.weights c i :=
    single_le_sum (f := fun j ↦ ‖dyn c j‖⁻¹) (fun _ _ ↦ by positivity)
      (mem_range.mpr (lt_add_one i))
  have t := parameter_upper e
  have h : ‖dyn c i‖⁻¹ * ‖deriv (critical i) c‖ ≤ Renorm.weights c i := by
    rw [inv_mul_le_iff₀ p]
    exact t
  rw [response,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith

public theorem double_weight (c : ℂ) {m n : ℕ} (l : m ≤ n)
    (h : (∑ i ∈ range (n+1), response c i) - (∑ i ∈ range (m+1), response c i) ≤ 1/4) :
    Renorm.weights c n ≤ 2*Renorm.weights c m := by
  have t : range (m+1) ⊆ range (n+1) := range_mono (by omega)
  have a : Renorm.weights c n - Renorm.weights c m ≤ 2*Renorm.weights c n *
      ((∑ i ∈ range (n+1), response c i) - (∑ i ∈ range (m+1), response c i)) := by
    unfold Renorm.weights
    rw [← sum_sdiff_eq_sub t,← sum_sdiff_eq_sub t,mul_sum]
    apply sum_le_sum
    intro i hi
    apply (weight_step c i).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (weights_mono c (Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp hi).1))) (by norm_num))
        (response_pos c i).le
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*Renorm.weights c n by
    have := weights_pos c n; positivity)]

public theorem inverse_of_response (s : Summable (response c)) :
    Summable (fun i ↦ ‖(dyn c i)⁻¹‖) := by
  obtain ⟨m,t⟩ := ((s.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).eventually_const_lt
    (sub_lt_self _ (show 0 < (1:ℝ)/4 by norm_num))).exists
  change (∑' i, response c i) - 1/4 < ∑ i ∈ range (m+1), response c i at t
  have a (n) : Renorm.weights c n ≤ 2*Renorm.weights c m := by
    rcases le_total m n with l|l
    · exact double_weight c l (by
        linarith [s.sum_le_tsum (range (n+1)) (fun _ _ ↦ (response_pos _ _).le)])
    · linarith [weights_mono c l,weights_pos c m]
  refine summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (c := 2*Renorm.weights c m) ?_
  intro n
  cases n with
  | zero => simpa only [range_zero,sum_empty] using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (weights_pos c m).le
  | succ n => simpa only [norm_inv,Renorm.weights] using a n

public theorem tests (a : c ∈ M) (d : ∀ n, dyn c n ≠ 0) :
    Summable (response c) ↔ Summable (fun i ↦ ‖(dyn c i)⁻¹‖) :=
  ⟨inverse_of_response,fun s ↦ (Regular.mk a d s).comparison⟩

end
end MandelbrotArea.Periods.SummableOrbit
