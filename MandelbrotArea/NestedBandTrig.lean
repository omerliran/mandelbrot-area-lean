module

public import MandelbrotArea.NestedBandBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# Recovering strip heights from cotangent ranks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {a b : ℝ}

private theorem strip_sine_pos (u : a ∈ Ioo (0:ℝ) 1) : 0 < Real.sin (π*a) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos u.1)
    (mul_lt_of_lt_one_right Real.pi_pos u.2)

private theorem strip_cot_anti :
    StrictAntiOn (fun t : ℝ => Real.cos (π*t) / Real.sin (π*t)) (Ioo 0 1) := by
  intro x u y v h
  have s := strip_sine_pos (show y-x ∈ Ioo (0:ℝ) 1 from
    ⟨sub_pos.mpr h, (sub_lt_self y u.1).trans v.2⟩)
  rw [mul_sub, Real.sin_sub] at s
  apply (div_lt_div_iff₀ (strip_sine_pos v) (strip_sine_pos u)).mpr
  linarith only [s]

public theorem strip_cot_eq (u : a ∈ Ioo (0:ℝ) 1) (v : b ∈ Ioo (0:ℝ) 1)
    (e : Real.cos (π*a) / Real.sin (π*a) = Real.cos (π*b) / Real.sin (π*b)) : a = b :=
  strip_cot_anti.injOn u v e

public theorem strip_cot_sum (u : a ∈ Ioo (0:ℝ) 1) (v : b ∈ Ioo (0:ℝ) 1)
    (e : Real.cos (π*a) / Real.sin (π*a) + Real.cos (π*b) / Real.sin (π*b) < 0) :
    1 < a+b := by
  by_contra! h
  have s := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_pos Real.pi_pos (add_pos u.1 v.1)).le (mul_le_of_le_one_right Real.pi_pos.le h)
  rw [mul_add, Real.sin_add] at s
  rw [← lt_sub_iff_add_lt, zero_sub, ← neg_div,
    div_lt_div_iff₀ (strip_sine_pos u) (strip_sine_pos v)] at e
  linarith only [s, e]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
