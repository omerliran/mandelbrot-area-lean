module

public import MandelbrotArea.StripTraceBasic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Closed time intervals in either orientation of a physical leaf
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℝ} {t₀ t₁ : I}

public theorem stripTime_leafTime (q : a ≠ b) (t : I) :
    stripTime a b (leafTime a b t) = t := by
  rw [stripTime, leafTime, add_sub_cancel_left, mul_comm (b-a),
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr q.symm), projIcc_val]

public theorem leafTime_in (q : a ≠ b) (p : t₀ ∈ Ioo (0:I) 1) :
    leafTime a b t₀ ∈ Ioo (min a b) (max a b) := by
  have l : 0 < t₀.val := p.1
  have u : 0 < 1 - t₀.val := sub_pos.mpr p.2
  unfold leafTime
  rcases q.lt_or_gt with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    exact ⟨lt_add_of_pos_right _ (mul_pos (sub_pos.mpr h) l),
      by linarith only [mul_pos (sub_pos.mpr h) u]⟩
  · rw [min_eq_right h.le, max_eq_left h.le]
    exact ⟨by linarith only [mul_pos (sub_pos.mpr h) u],
      by linarith only [mul_pos (sub_pos.mpr h) l]⟩

/-- Each time between the two images comes from the original closed interval,
regardless of the order of those images. -/
public theorem stripTime_maps (q : a ≠ b) (p : t₀ ≤ t₁) :
    MapsTo (stripTime a b) (uIcc (leafTime a b t₀) (leafTime a b t₁)) (Icc t₀ t₁) := by
  have c : Continuous (leafTime a b) :=
    continuous_const.add (continuous_const.mul continuous_subtype_val)
  intro t h
  obtain ⟨u,m,rfl⟩ := intermediate_value_uIcc (a := t₀) (b := t₁) c.continuousOn h
  rw [stripTime_leafTime q]
  rwa [uIcc_of_le p] at m

end MandelbrotArea.Periods.Renorm.Coverage.Surface
