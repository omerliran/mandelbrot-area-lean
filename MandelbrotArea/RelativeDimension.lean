module

public import MandelbrotArea.RelativeTree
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Dimension in an arbitrary root window

The change of root multiplies all distance estimates by the initial
parameter scale. It leaves the dimension exponent unchanged.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


open Imaginary
open scoped ENNReal

namespace Tree

variable (V : GoodWindow)

@[expose] public def image (v : ℕ → Fin 32) := choose V (encode v)

public lemma lower (v : ℕ → Fin 32) (n : ℕ) :
    ‖V.val.t‖ * (((32:ℝ)^n)⁻¹ ^ 57) ≤ ‖(node V (encode v) n).val.t‖ := by
  induction n with
  | zero => simp [node]
  | succ n ih =>
    have l := digit_length (v n)
    have u : 3*8^(digit (v n)).count ≤ (32:ℝ)^57 := by
      have b := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) l
      linarith
    have p : (encode v n).direction ≠ none := by simp [encode,digit]
    rw [node,pow_succ _ n,mul_inv,mul_pow,← mul_assoc]
    apply le_trans _ ((encode v n).scale _ p)
    apply mul_le_mul ih _ (by positivity) (norm_nonneg _)
    rw [inv_pow,← one_div]
    exact one_div_le_one_div_of_le (by positivity) u

public theorem dimension : (1:ℝ≥0∞)/57 ≤ dimH (range (image V)) := by
  have a := V.val.pos_t
  have t := digit_dimension (by decide : 1 < 32) (by decide : 0 < 57) (image V)
    (by positivity : (0:ℝ) < 8^(94+2) / ‖V.val.t‖) (by
      intro v w n p q
      have h : ∀ i < n, encode v i = encode w i := fun i u ↦ congrArg digit (p i u)
      have e : encode v n ≠ encode w n := fun b ↦ q (digit_injective b)
      have l := apart V h e (digit_length (v n)) (digit_length (w n))
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm] at l
      rw [div_mul_eq_mul_div,le_div_iff₀ a,mul_comm _ ‖V.val.t‖]
      push_cast
      exact (lower V v n).trans l)
  simpa using t

end Tree

end
end MandelbrotArea.Periods.Renorm.Landing
