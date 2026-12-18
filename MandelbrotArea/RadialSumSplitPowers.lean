module

public import MandelbrotArea.RadialSumSplitReal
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
# Rational moments of the fixed quadratic projection
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Split

open Susceptibility
open Lauricella (K)

open Arithmetic (coordinate)
open scoped Classical
open Polynomial

@[expose] public def scalar : ℕ → ℚ
  | 0 => 2
  | 1 => 1
  | n+2 => scalar (n+1) - 2*scalar n

public lemma one_minus : (1-weight)^2-(1-weight)+2 = 0 := by
  linear_combination relation

public theorem scalar_eq (n : ℕ) : (scalar n:ℂ) = weight^n+(1-weight)^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [scalar]
  | one => norm_num [scalar]
  | more n i j =>
    rw [scalar]
    push_cast
    rw [i,j,pow_add,pow_add,pow_succ,pow_succ]
    linear_combination -weight^n*relation-(1-weight)^n*one_minus

@[expose] public def factor (i j : ℕ) := (2:ℚ)^(min i j) * scalar (max i j-min i j)

public lemma factor_eq (i j : ℕ) :
    (factor i j:ℂ) = weight^i*(1-weight)^j+(1-weight)^i*weight^j := by
  have s : (2:ℂ) = weight*(1-weight) := by linear_combination relation
  rw [factor,Rat.cast_mul,scalar_eq,Rat.cast_pow]
  push_cast
  rw [s,mul_pow]
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
    conv_rhs =>
      rw [← Nat.add_sub_of_le h,pow_add,pow_add]
    ring
  rw [min_eq_right h,max_eq_left h]
  conv_rhs =>
    rw [← Nat.add_sub_of_le h,pow_add,pow_add]
  ring

@[expose] public def amplitude (A : ℚ[X]) (u : Node p) := aeval (coordinate u) A
@[expose] public def mass (A : ℚ[X]) (w : Pair p) := amplitude A w.1 * amplitude A w.2

@[expose] public def jetMoment (p : ℕ) (A : ℚ[X]) (n : ℕ) := Arithmetic.residue p (A * X^n)

public theorem jetMoment_eq (p : ℕ) (A : ℚ[X]) (n : ℕ) :
    (jetMoment p A n:ℂ) = ∑ u : Node p, amplitude A u * (coordinate u)^n := by
  simp only [jetMoment,Arithmetic.trace,map_mul,map_pow,aeval_X,amplitude]

@[expose] public def powers (p : ℕ) (A : ℚ[X]) (n : ℕ) :=
  (∑ i ∈ Finset.range (n+1), factor i (n-i) * jetMoment p A i * jetMoment p A (n-i) *
    (n.choose i:ℚ))/2

@[expose] public def sumAt (p : ℕ) (A : ℚ[X]) (n : ℕ) (a b : ℂ) :=
  ∑ t : Pair p, mass A t * (a*coordinate t.1 + b*coordinate t.2)^n

public lemma expansion (p : ℕ) (A : ℚ[X]) (n : ℕ) (a b : ℂ) :
    sumAt p A n a b = ∑ i ∈ Finset.range (n+1),
      a^i*b^(n-i)*(jetMoment p A i:ℂ)*(jetMoment p A (n-i):ℂ)*(n.choose i:ℂ) := by
  simp only [sumAt,add_pow,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [jetMoment_eq, jetMoment_eq,Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [mass,mul_pow,mul_pow]
  ring

public theorem powers_eq (p : ℕ) (A : ℚ[X]) (n : ℕ) :
    (powers p A n:ℂ) = ∑ t : Pair p, mass A t * point t ^ n := by
  have d : sumAt p A n (1-weight) weight = sumAt p A n weight (1-weight) := by
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun t ↦ ?_
    simp only [Equiv.prodComm_apply,mass,Prod.fst_swap,Prod.snd_swap]
    rw [mul_comm (amplitude A t.1),add_comm]
  change (powers p A n:ℂ) = sumAt p A n weight (1-weight)
  have e : 2*sumAt p A n weight (1-weight) =
      sumAt p A n weight (1-weight) + sumAt p A n (1-weight) weight := by rw [d,two_mul]
  rw [powers,Rat.cast_div,Rat.cast_sum]
  push_cast
  rw [div_eq_iff (by norm_num),mul_comm (sumAt _ _ _ _ _),e,expansion,expansion,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [factor_eq]
  ring

end TracePair.Split

end
end MandelbrotArea.Periods.RadialSum
