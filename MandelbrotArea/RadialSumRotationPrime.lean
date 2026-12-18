module

public import MandelbrotArea.RadialSumChebyshevEndpoint
public import MandelbrotArea.RadialSumProductMoments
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
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Coprime weights for retaining the unweighted areas
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Rotation

open Susceptibility
open Lauricella (K)

open ArithmeticFunction

@[expose] public def localFactor (q : ℕ) : ℝ := (1+1/(q:ℝ)^2)⁻¹
@[expose] public def weight (n : ℕ) := ∏ q ∈ n.primeFactors, localFactor q

public lemma factor_pos (q : ℕ) : 0 < localFactor q := by rw [localFactor]; positivity

public lemma factor_bound (q : ℕ) : localFactor q ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

public lemma weight_one : weight 1 = 1 := by simp [weight]

public lemma weight_prime (h : q.Prime) : weight q = localFactor q := by
  rw [weight,h.primeFactors,Finset.prod_singleton]

public lemma weight_mul (t : Nat.Coprime n m) : weight (n*m) = weight n * weight m := by
  rw [weight,t.primeFactors_mul,Finset.prod_union t.disjoint_primeFactors]
  rfl

public lemma weight_pos (n : ℕ) : 0 < weight n := Finset.prod_pos fun i _ ↦ factor_pos i

public lemma weight_bound (n : ℕ) : weight n ≤ 1 := by
  rw [weight]
  induction n.primeFactors using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.prod_insert h]
    exact (mul_le_of_le_one_right (factor_pos i).le ih).trans (factor_bound i)

@[expose] public def localSeries (p d : ℕ) : ℝ :=
  if Nat.Coprime d p then (moebius d : ℝ)*weight d / d^2 else 0

public lemma series_mul (p : ℕ) (t : Nat.Coprime n m) :
    localSeries p (n*m) = localSeries p n * localSeries p m := by
  simp only [localSeries,Nat.coprime_mul_iff_left,isMultiplicative_moebius.map_mul_of_coprime t,
    weight_mul t,Int.cast_mul,Nat.cast_mul,mul_pow]
  split_ifs <;> first | solve | ring | tauto

public lemma series_one (p : ℕ) : localSeries p 1 = 1 := by
  simp [localSeries,weight_one]

public lemma series_zero (p : ℕ) : localSeries p 0 = 0 := by simp [localSeries]

public lemma series_small (p d : ℕ) : ‖localSeries p d‖ ≤ 1/(d:ℝ)^2 := by
  rw [localSeries]
  split
  · rw [norm_div,norm_mul,Real.norm_of_nonneg (weight_pos _).le,norm_pow,Real.norm_natCast]
    have v : ‖(moebius d : ℝ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs]; exact_mod_cast abs_moebius_le_one
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _) (weight_bound _)).trans v)
      (by positivity)
  rw [norm_zero]; positivity

public lemma series_norm (p : ℕ) : Summable (fun d ↦ ‖localSeries p d‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (series_small p) hasSum_zeta_two.summable

public lemma local_sum (p : ℕ) (t : q.Prime) :
    ∑' k : ℕ, localSeries p (q^k) = if q ∣ p then 1 else localFactor q := by
  have a (k : ℕ) (e : k ∉ Finset.range 2) : localSeries p (q^k) = 0 := by
    have u : 2 ≤ k := Nat.not_lt.mp (mt Finset.mem_range.mpr e)
    simp [localSeries,moebius_apply_prime_pow t (by omega : k ≠ 0),show k ≠ 1 by omega]
  rw [tsum_eq_sum a,Finset.sum_range_succ,Finset.sum_range_one,pow_zero,series_one,pow_one]
  by_cases e : q ∣ p
  · rw [localSeries,ite_eq_right (mt t.coprime_iff_not_dvd.mp (not_not.mpr e)),add_zero,ite_eq_left e]
  rw [localSeries,ite_eq_left (t.coprime_iff_not_dvd.mpr e),ite_eq_right e]
  rw [moebius_apply_prime t,weight_prime t,localFactor]
  have v : 1+1/(q:ℝ)^2 ≠ 0 := by positivity
  have b : (q:ℝ) ≠ 0 := by exact_mod_cast t.ne_zero
  push_cast
  field_simp
  ring

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
