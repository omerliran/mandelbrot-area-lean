module

public import MandelbrotArea.PreimageCoverage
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
# First and second variations from signed derivative products alone

The last partial sum is the first variation multiplied by the
signed spatial gain. The second variation is a weighted sum of
squares of the earlier partial sums.
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

@[expose] public def prefixD (q i : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range (i+1), D q j t

@[expose] public def price (q i : ℕ) (t : ℝ) :=
  D q i t * prefixD q i t / (D q (i+1) t)^2

@[expose] public def priceSum (q n : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range n, price q j t

@[expose] public def weightedSum (q n : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range n, price q j t * prefixD q j t

variable (h : Shadow t q z)
include h

public lemma gain_eq (l : i < q) :
    D q i t * (1 - v q i t) = prefixD q i t := by
  induction i with
  | zero => simp [prefixD,D]
  | succ i ih =>
    rw [prefixD,Finset.sum_range_succ,← prefixD,← ih (by omega),v_step h (i:=i) (by omega),D]
    ring

public lemma velocity_eq (l : i < q-1) :
    v q (i+1) t = -prefixD q i t / D q (i+1) t := by
  rw [eq_div_iff (D_ne h (by omega)),← gain_eq h (by omega),v_step h l,D]
  ring

public lemma term_eq (l : i < q-1) :
    v q (i+1) t / mark q (i+1) t = -2 * price q i t := by
  have d := mark_ne h l
  have y := D_ne h (show i < q by omega)
  rw [velocity_eq h l,price,D]
  field_simp

public theorem rate_eq (l : i < q) : rate q i t = -2 * priceSum q i t := by
  rw [rate,priceSum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ term_eq h (by have := Finset.mem_range.mp hj; omega)

public theorem acceleration_eq (l : i < q) :
    D q i t * acc q i t = -2 * weightedSum q i t := by
  induction i with
  | zero => simp [weightedSum]
  | succ i ih =>
    have y := ih (by omega)
    rw [acc_step h (by omega),velocity_eq h (by omega)] at y
    rw [weightedSum,Finset.sum_range_succ,← weightedSum,price,div_pow,neg_sq] at *
    rw [D] at y ⊢
    simp only [div_eq_mul_inv] at y ⊢
    linear_combination y

end
end MandelbrotArea.Rigidity.Segment
