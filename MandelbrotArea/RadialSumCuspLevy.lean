module

public import MandelbrotArea.RadialSumSaddleTransform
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
# Positivity of the prime-filtered principal weights
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cusp

open Susceptibility Rotation Forward Transfer Deform Disk Endpoint
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

open ArithmeticFunction

@[expose] public def tax (q : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ (n:ℝ)*localSeries q n, by simp⟩

@[expose] public def levy (q : ℕ) : ArithmeticFunction ℝ := tax q * ↑ArithmeticFunction.zeta

public lemma tax_eq (q n : ℕ) : tax q n = (n:ℝ)*localSeries q n := rfl

public lemma levy_eq (q n : ℕ) :
    levy q n = ∑ k ∈ n.divisors, (k:ℝ)*localSeries q k := coe_mul_zeta_apply

public lemma mult (q : ℕ) : (levy q).IsMultiplicative := by
  refine IsMultiplicative.mul ?_ isMultiplicative_zeta.natCast
  refine ⟨by simp [tax_eq,Rotation.series_one],?_⟩
  intro m n h
  rw [tax_eq,tax_eq,tax_eq,series_mul q h,Nat.cast_mul];ring

public lemma prime_power (q : ℕ) (h : p.Prime) (v : 0 < k) :
    levy q (p^k) = 1 + (p:ℝ)*localSeries q p := by
  rw [levy_eq,Nat.divisors_prime_pow h,Finset.sum_map]
  let f (i : ℕ) := (↑(p^i):ℝ)*localSeries q (p^i)
  have y : Finset.range 2 ⊆ Finset.range (k+1) := Finset.range_mono (by omega)
  have a : ∑ i ∈ Finset.range 2, f i = ∑ i ∈ Finset.range (k+1), f i := by
    refine Finset.sum_subset y fun i _ e ↦ ?_
    have b : 2 ≤ i := Nat.not_lt.mp (mt Finset.mem_range.mpr e)
    simp [f,localSeries,moebius_apply_prime_pow h (by omega : i ≠ 0),show i ≠ 1 by omega]
  change ∑ i ∈ Finset.range (k+1), f i = _
  rw [←a,Finset.sum_range_succ,Finset.sum_range_one]
  simp [f,Rotation.series_one]

public lemma levy_prime_power (q : ℕ) (h : p.Prime) (v : 0 < k) :
    1/2 ≤ levy q (p^k) := by
  rw [prime_power q h v]
  have b := series_small q p
  rw [Real.norm_eq_abs] at b
  have c : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  have t : 0 < (p:ℝ) := by linarith
  have a := mul_le_mul_of_nonneg_left (abs_le.mp b).1 t.le
  have y : (p:ℝ)*(-(1/(p:ℝ)^2)) = -(1/(p:ℝ)) := by field_simp
  rw [y] at a
  linarith only [a,one_div_le_one_div_of_le (by norm_num) c]

public lemma levy_prime (q : ℕ) (h : p.Prime) : 1/2 ≤ levy q p := by
  simpa only [pow_one] using levy_prime_power q h one_pos

public theorem levy_nonneg (q n : ℕ) : 0 ≤ levy q n := by
  rcases Nat.eq_zero_or_pos n with rfl|e
  · simp
  rw [(mult q).multiplicative_factorization _ e.ne',Finsupp.prod]
  refine Finset.prod_nonneg fun p h ↦ ?_
  have a := Nat.prime_of_mem_primeFactors (show p ∈ n.primeFactors by
    rwa [←Nat.support_factorization])
  exact (by norm_num : (0:ℝ) ≤ 1/2).trans (levy_prime_power q a
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)))

@[expose] public def amount (q j : ℕ) :=
  if q ∣ j then Rotation.weight q / q * levy q (j/q) else 0

public lemma amount_nonneg (q j : ℕ) : 0 ≤ amount q j := by
  rw [amount]
  split
  · exact mul_nonneg (div_nonneg (Rotation.weight_pos _).le (by positivity)) (levy_nonneg _ _)
  exact le_rfl

public lemma amount_prime (t : 0 < q) (h : p.Prime) :
    Rotation.weight q / (2*q) ≤ amount q (q*p) := by
  rw [amount,ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ t]
  have := Rotation.weight_pos q
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (levy_prime q h) (by positivity : 0 ≤ Rotation.weight q/q))

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
