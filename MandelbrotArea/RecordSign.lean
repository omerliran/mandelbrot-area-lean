module

public import MandelbrotArea.RecordFactor
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Testing the two signs after division by the central derivative
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Records
variable {n j l m r : ℕ} {X U V : ℕ → ℝ}

public lemma sumLast (p : l ≤ i) :
    total U l (i+1) = total U l i + U i :=
  Finset.sum_Ico_succ_top p _

public lemma sumFirst (p : i < r) :
    total U i r = U i + total U (i+1) r :=
  Finset.sum_eq_sum_Ico_succ_bot p _

public lemma tail_control (p : l ≤ r) (h : ∀ j, l ≤ j → j < r →
    |U j| ≤ V (j+1) - V j) :
    |total U l r| ≤ V r - V l := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_Ico_sub V p]
  exact Finset.sum_le_sum fun i e ↦ h _ (Finset.mem_Ico.mp e).1 (Finset.mem_Ico.mp e).2

public lemma sign_of_tail {x y : ℝ} (h : |x| ≤ |y|) : 0 ≤ (x+y)*y := by
  have k := mul_le_mul_of_nonneg_right h (abs_nonneg y)
  rw [← abs_mul,← sq,sq_abs] at k
  nlinarith only [neg_le_abs (x*y),k]

public lemma sign_of_left (p : l ≤ i) (h : |total U l i| ≤ |U i|) :
    0 ≤ total U l (i+1) * U i := by
  rw [sumLast p]
  exact sign_of_tail h

public lemma sign_of_right (p : i < r) (h : |total U (i+1) r| ≤ |U i|) :
    0 ≤ total U i r * U i := by
  rw [sumFirst p,add_comm]
  exact sign_of_tail h

public theorem product_of_signs (h : Shadow t q z) (s : i < q-1)
    (e : 0 ≤ total (forward q t) l (i+1) * forward q t i)
    (f : 0 ≤ total (reverse q t) i r * reverse q t i) :
    0 ≤ total (forward q t) l (i+1) * total (reverse q t) i r := by
  have j : 0 < forward q t i * reverse q t i := by
    rw [reverse,forward,← mul_div_assoc,← sq]
    exact div_pos (sq_pos_of_ne_zero (D_ne h (by omega)))
      (sq_pos_of_ne_zero (D_ne h (by omega)))
  apply nonneg_of_mul_nonneg_left _ j
  rw [mul_mul_mul_comm]
  exact mul_nonneg e f

end Records

end
end MandelbrotArea.Rigidity.Segment
