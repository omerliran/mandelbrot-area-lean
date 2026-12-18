module

public import MandelbrotArea.RadialSumCompareAverage
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A binomial maximum at the selected order
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Saddle

open Susceptibility Rotation Forward Transfer Deform Compare
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

@[expose] public def coin (x : ℝ) (n j : ℕ) :=
  (n.choose j:ℝ) * x^(n-j) / (1+x)^n

public lemma coin_nonneg (h : 0 < x) (n j : ℕ) : 0 ≤ coin x n j := by unfold coin;positivity

public lemma coin_sum (h : 0 < x) (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), coin x n j = 1 := by
  rw [coin_sum_aux]
  exact div_self (by positivity)
where
  coin_sum_aux : ∑ j ∈ Finset.range (n+1), coin x n j = (1+x)^n/(1+x)^n := by
    unfold coin
    rw [←Finset.sum_div]
    congr 1
    rw [add_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow,one_mul,mul_comm]

public lemma coin_le (h : 0 < x) (e : j ≤ n) : coin x n j ≤ 1 :=
  (Finset.single_le_sum (s:=Finset.range (n+1)) (f:=coin x n)
    (fun _ _ ↦ coin_nonneg h _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le e))).trans_eq
      (coin_sum h n)

public lemma coin_step (e : j < n) (x : ℝ) :
    coin x n (j+1)*((j:ℝ)+1)*x = coin x n j * ((n:ℝ)-j) := by
  have y : (n.choose (j+1):ℝ)*((j:ℝ)+1) = (n.choose j:ℝ)*((n:ℝ)-j) := by
    rw [← Nat.cast_sub e.le]
    exact_mod_cast Nat.choose_succ_right_eq n j
  rw [coin,coin,show n-j=n-(j+1)+1 by omega,pow_succ x (n-(j+1))]
  linear_combination (x^(n-(j+1))*x/(1+x)^n)*y

public lemma before (h : 0 < x) (a : m ≤ n) (e : (m:ℝ)*(1+x) ≤ n+1) (y : j < m) :
    coin x n j ≤ coin x n (j+1) := by
  have b : (j:ℝ)+1 ≤ m := by exact_mod_cast y
  have c := mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ 1+x)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((j:ℝ)+1)*x)
  rw [←mul_assoc (coin _ _ (j+1)),coin_step (y.trans_le a)]
  exact mul_le_mul_of_nonneg_left (by linarith) (coin_nonneg h _ _)

public lemma after (h : 0 < x) (e : (n:ℝ)+1 ≤ (m+1)*(1+x)) (y : m ≤ j) (a : j < n) :
    coin x n (j+1) ≤ coin x n j := by
  have b : (m:ℝ)+1 ≤ j+1 := by exact_mod_cast Nat.succ_le_succ y
  have c := mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ 1+x)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((j:ℝ)+1)*x)
  rw [←mul_assoc (coin _ _ (j+1)),coin_step a]
  exact mul_le_mul_of_nonneg_left (by linarith) (coin_nonneg h _ _)

public theorem peak (h : 0 < x) (a : m ≤ n)
    (u : (m:ℝ)*(1+x) ≤ n+1) (v : (n:ℝ)+1 ≤ (m+1)*(1+x)) :
    1 ≤ ((n:ℝ)+1) * coin x n m := by
  have y (j : ℕ) (e : j ∈ Finset.range (n+1)) : coin x n j ≤ coin x n m := by
    rcases le_total j m with b|b
    · have f : Monotone (fun i ↦ coin x n (min i m)) := by
        refine monotone_nat_of_le_succ fun i ↦ ?_
        rcases lt_or_ge i m with g|g
        · rw [min_eq_left g.le,min_eq_left g]
          exact before h a u g
        rw [min_eq_right g,min_eq_right (by omega : m ≤ i+1)]
      simpa only [min_eq_left b,min_self] using f b
    have c := Nat.le_of_lt_succ (Finset.mem_range.mp e)
    induction j, b using Nat.le_induction with
    | base => exact le_rfl
    | succ i b ih =>
      exact (after h v b c).trans (ih (Finset.mem_range.mpr (by omega)) (by omega))
  have z := Finset.sum_le_card_nsmul (Finset.range (n+1)) _ _ y
  rwa [coin_sum h,Finset.card_range,nsmul_eq_mul,Nat.cast_add_one] at z

end TracePair.Saddle

end
end MandelbrotArea.Periods.RadialSum
