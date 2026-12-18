module

public import MandelbrotArea.TraceAssembly
public import MandelbrotArea.DeepReturn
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Two specializations of the inverse derivative series
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}



@[expose] public def hPartial (n : ℕ) (c x : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n+1), x^j * (dyn c j)⁻¹

public theorem hPartial_one (l : dyn c n ≠ 0) :
    hPartial n c 1 = deriv (critical n) c / dyn c n := by
  simp only [hPartial,one_pow,one_mul,Renorm.ratio_up_to l]

public theorem hPartial_two (l : dyn c n ≠ 0) :
    c * hPartial n c 2 = 2^n * critical n c / dyn c n := by
  induction n with
  | zero => simp [hPartial,dyn,orbit,critical]
  | succ n ih =>
    have b := Return.dyn_before l (Nat.le_succ _)
    have y : 2*critical n c ≠ 0 :=
      left_ne_zero_of_mul (show 2*critical n c * dyn c n ≠ 0 by rwa [← dyn_succ])
    unfold hPartial at *
    rw [Finset.sum_range_succ,mul_add,ih b,dyn_succ,critical,pow_succ]
    field_simp

public theorem logarithmic (l : dyn c n ≠ 0) (e : c ≠ 0) (v : critical n c ≠ 0) :
    hPartial n c 1 / hPartial n c 2 =
      c * deriv (critical n) c / (2^n * critical n c) := by
  rw [hPartial_one l,← mul_div_mul_left _ _ e,hPartial_two l]
  field_simp

/-- The polynomial at infinity has degree offset 2ⁿ−1. -/
public lemma offset (n : ℕ) : degreeOffset n + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ,← ih,degreeOffset]
    omega

@[expose] public def atInfinity (n : ℕ) (x z : ℂ) :=
  ∑ j ∈ Finset.range (n+1), x^j * (z^j * reversed z j)

public lemma atInfinity_zero (n : ℕ) (x : ℂ) : atInfinity n x 0 = 1 := by
  rw [atInfinity,Finset.sum_range_succ']
  simp [reversed]

public lemma atInfinity_eq (n : ℕ) (x : ℂ) (e : z ≠ 0) :
    atInfinity n x z = hPartial n z⁻¹ x := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [reversed_eq e,inv_pow,mul_inv_cancel_left₀ (pow_ne_zero _ e)]

public lemma atInfinity_analytic (n : ℕ) (x : ℂ) : AnalyticAt ℂ (atInfinity n x) 0 := by
  unfold atInfinity
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.fun_mul
    ((analyticAt_id.fun_pow _).fun_mul (reversed_at i))

end
end MandelbrotArea.Periods.Susceptibility
