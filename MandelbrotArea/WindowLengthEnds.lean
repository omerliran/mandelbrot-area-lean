module

public import MandelbrotArea.WindowLengthBasic
import Mathlib.Tactic.Linarith

/-!
# Exponential radii near and away from the ends of a passage
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {Idx : Type} {S : Layout Idx} {E : Passage S} {x : ℝ}

/-- A point outside the buffered middle satisfies the comparison with
at least one endpoint, allowing equality at either cut. -/
public theorem Passage.near_end (m : x ∉ E.middle) :
    Real.exp (π*x) * Real.exp (-π) ≤ E.near ∨
      E.far * Real.exp (-π) ≤ Real.exp (π*x) := by
  have shift (t : ℝ) : Real.exp (π*t) * Real.exp (-π) = Real.exp (π*(t-1)) := by
    rw [mul_sub, mul_one, sub_eq_add_neg, Real.exp_add]
  rcases le_or_gt x (E.lo+1) with h | h
  · left
    rw [shift, ← exp_abscissa E.data.near_pos, Real.exp_le_exp,
      mul_le_mul_iff_right₀ Real.pi_pos]
    exact (sub_le_iff_le_add).mpr h
  · right
    rw [← exp_abscissa E.data.far_pos, shift, Real.exp_le_exp,
      mul_le_mul_iff_right₀ Real.pi_pos]
    exact le_of_not_gt fun j => m ⟨h, j⟩

/-- A full unit of logarithmic separation gives a radial factor
strictly larger than four on both sides. -/
public theorem Passage.buffered (m : x ∈ E.middle) :
    4*E.near < Real.exp (π*x) ∧ 4*Real.exp (π*x) < E.far := by
  have four : 4 < Real.exp π := by
    linarith only [Real.pi_gt_three, Real.add_one_le_exp π]
  have step (r t : ℝ) (h : r+1 < t) : 4*Real.exp (π*r) < Real.exp (π*t) := by
    apply (mul_lt_mul_of_pos_right four (Real.exp_pos (π*r))).trans
    rw [← Real.exp_add, Real.exp_lt_exp, add_comm]
    simpa only [mul_add, mul_one] using mul_lt_mul_of_pos_left h Real.pi_pos
  rw [← exp_abscissa E.data.near_pos, ← exp_abscissa E.data.far_pos]
  exact ⟨step E.lo x m.1, step x E.hi (lt_sub_iff_add_lt.mp m.2)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
