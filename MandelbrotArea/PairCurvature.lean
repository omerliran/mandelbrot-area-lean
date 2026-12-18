module

public import MandelbrotArea.MarkOrder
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
# Curvature of a real inverse orbit from pairs of positions
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

variable {n j : ℕ}

@[expose] public def pairRow (q j : ℕ) (t : ℝ) :=
  4 * priceSum q j t * prefixD q j t - weightedSum q j t

@[expose] public def pairs (q n : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range n, pairRow q j t * D q j t / D q (j+1) t ^ 2

public lemma pairRow_eq (q j : ℕ) (t : ℝ) :
    pairRow q j t = ∑ i ∈ Finset.range j, price q i t *
      (4*prefixD q j t-prefixD q i t) := by
  rw [pairRow,priceSum,weightedSum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

public theorem pair_sum (h : Shadow t q z) (l : n < q) :
    turn q n t + 2 * rate q n t ^ 2 = 4 * pairs q n t := by
  induction n with
  | zero => simp [turn,pairs]
  | succ i ih =>
    have r := ih (by omega)
    have a := mark_ne h (i:=i) (by omega)
    have b := D_ne h (i:=i) (by omega)
    have f := acceleration_eq h (i:=i) (by omega)
    have e : acc q (i+1) t = (acc q i t - 2 * v q (i+1) t ^ 2) / (2 * mark q (i+1) t) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero a)]
      linarith only [acc_step h (i:=i) (by omega)]
    rw [turn,Finset.sum_range_succ,← turn,pairs,Finset.sum_range_succ,← pairs,
      rate_step,e,velocity_eq h (i:=i) (by omega),
      rate_eq h (i:=i) (by omega),pairRow,D]
    rw [rate_eq h (i:=i) (by omega)] at r
    field_simp
    linear_combination (4 * mark q (i+1) t ^ 4 * D q i t ^ 2)*r +
      (2 * mark q (i+1) t ^ 2 * D q i t)*f

/-- Signed sum including the endpoint. There are no divisors involving
a partial sum of signed derivatives. -/
@[expose] public def balance (q n : ℕ) (t : ℝ) :=
  D q n t * pairRow q n t + 4 * (mark q n t-t) * D q n t ^ 2 * pairs q n t

public lemma balance_eq (h : Shadow t q z) (l : n < q) :
    D q n t^2 * bend q n t = -2 * balance q n t := by
  have f := acceleration_eq h l
  have a := gain_eq h l
  rw [bend,pair_sum h l,rate_eq h l,balance,pairRow,← a]
  linear_combination -(D q n t)*f

public theorem deriv_pair (h : Shadow t q z) (l : n < q) :
    HasDerivAt (fun x ↦ D q n x^2 * change q n x) (-2 * balance q n t) t :=
  (profile_second h l).congr_deriv (balance_eq h l)

end
end MandelbrotArea.Rigidity.Segment
