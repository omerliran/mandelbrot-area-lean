module

public import MandelbrotArea.CoreColumnBasic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Radii and length of a logarithmic interval
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {p q x : ℝ}

public theorem base_iff (i : 0 < p) (j : 0 < q) :
    x ∈ baseSpan p q ↔ Real.exp (π*x) ∈ Ioo p q := by
  have h (a b : ℝ) : a < b ↔ Real.exp (π*a) < Real.exp (π*b) := by
    rw [Real.exp_lt_exp,mul_lt_mul_iff_right₀ Real.pi_pos]
  rw [baseSpan,mem_Ioo,mem_Ioo,h (abscissa p) x,h x (abscissa q),
    exp_abscissa i,exp_abscissa j]

public theorem span_large (i : 0 < p) (j : 0 < q) (d : 2 < reach p q) : 200*p < q := by
  rw [reach,lt_div_iff₀ Real.pi_pos] at d
  apply (lt_div_iff₀ i).mp
  calc
    (200:ℝ) < (5/2:ℝ)^6 := by norm_num
    _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num)
      (by linarith only [Real.exp_one_gt_d9]) _
    _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    _ < Real.exp (Real.log (q/p)) :=
      Real.exp_lt_exp.mpr (by linarith only [Real.pi_gt_three,d])
    _ = q/p := Real.exp_log (div_pos j i)

public theorem ratio_large (i : 0 < p) (j : 0 < q) (d : 2 < reach p q) :
    99/100 < (q-p)/(q+p) := by
  rw [lt_div_iff₀ (add_pos j i)]
  linarith only [span_large i j d,i]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
