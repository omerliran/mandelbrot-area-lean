module

public import MandelbrotArea.CoreColumnBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Normalization and upper bound for the column height
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {p q x : ℝ}

public theorem roof_identity (i : 0 < p) (j : p < q) (x : ℝ) :
    2 * (p+q) * Real.exp (π*x) * (π * roof p q x) = Real.exp (π*x)^2 + p*q := by
  have k := add_pos i (i.trans j)
  rw [roof,Real.exp_neg]
  field_simp

/-- With radius between the two endpoints, the normalized angle is at most one half. -/
public theorem roof_bound (i : 0 < p) (j : p < q) (h : Real.exp (π*x) ∈ Ioo p q) :
    π * roof p q x ≤ 1/2 := by
  have k := mul_pos (mul_pos zero_lt_two (add_pos i (i.trans j))) (Real.exp_pos (π*x))
  apply le_of_mul_le_mul_left _ k
  rw [roof_identity i j]
  linarith only [mul_nonneg (sub_nonneg.mpr h.1.le) (sub_nonneg.mpr h.2.le)]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
