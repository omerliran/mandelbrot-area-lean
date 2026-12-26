module

public import MandelbrotArea.ShoreAxisBasic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

/-!
# Order and range in a coordinate on an ideal arc
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {l r s : ℝ}

/-- Swapping the endpoints would force an interior fixed point. -/
public theorem interval_order {f : ℝ → ℝ} (i : l < r) (c : ContinuousOn f (Icc l r))
    (e : f '' {l,r} = {l,r}) (a : ∀ s ∈ Ioo l r, f s ≠ s) : f l = l ∧ f r = r := by
  rw [image_pair,pair_eq_pair_iff] at e
  rcases e with fixed|⟨left,right⟩
  · exact fixed
  have h : (0:ℝ) ∈ Ioo (f r - r) (f l - l) := by
    rw [left,right]
    exact ⟨sub_neg.mpr i,sub_pos.mpr i⟩
  obtain ⟨t,j,v⟩ := intermediate_value_Ioo' i.le (c.sub continuousOn_id) h
  exact (a t j (sub_eq_zero.mp v)).elim

/-- Clearing the denominator gives a continuous function with opposite
signs at the endpoints. The denominator is positive at the interior root. -/
public theorem cross_onto (i : l < r) (a : 0 < s) :
    ∃ t ∈ Ioo l r, (r^2+1)*(t-l)/((r-t)*(r-l)) = s := by
  let F (t : ℝ) := (r^2+1)*(t-l) - s*((r-t)*(r-l))
  have p := sub_pos.mpr i
  have h : (0:ℝ) ∈ Ioo (F l) (F r) := by
    unfold F
    rw [sub_self,mul_zero,sub_self,zero_mul,mul_zero,sub_zero]
    exact ⟨sub_neg.mpr (mul_pos a (mul_pos p p)),mul_pos (add_pos_of_nonneg_of_pos
      (sq_nonneg _) one_pos) p⟩
  obtain ⟨t,j,v⟩ := intermediate_value_Ioo i.le (show ContinuousOn F (Icc l r) by
    unfold F
    fun_prop) h
  exact ⟨t,j,(div_eq_iff (mul_pos (sub_pos.mpr j.2) p).ne').mpr (sub_eq_zero.mp v)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
