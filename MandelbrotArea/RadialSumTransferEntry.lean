module

public import MandelbrotArea.RadialSumTransferChain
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
# The exact transfer entries at every integer exponent far from truncation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Transfer

open Susceptibility Rotation Deform Forward
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ}

public lemma odd_endpoint (h : ¬ Even (p+m)) (u : Even (p+i)) (n d : ℕ) :
    coeff (entry p n m i) d = 0 := by
  cases n with
  | zero =>
    have y : i ≠ m := fun a ↦ h (a ▸ u)
    rw [Forward.base]
    simp only [ite_eq_right y]
    exact Forward.zero _
  | succ n => rw [odd_entry h,Forward.zero]

public lemma is_even (h : 2*i ≤ p) : Even (p+(p-2*i)) := by
  rw [Nat.even_iff]
  omega

public lemma leg_factor (h : 2*i ≤ p) (e : i ≤ 2*j) (b : 2*j ≤ p) :
    Forward.factor p (p-2*i) (p-2*j) = (2:ℂ)^(p+1) * leg (-p) i (2*j-i) := by
  have y : (p-i).choose (p-2*j) = (p-i).choose (2*j-i) := by
    rw [← Nat.choose_symm (show 2*j-i ≤ p-i by omega)]
    congr 1
    omega
  rw [Forward.factor,show (p+(p-2*i))/2=p-i by omega,show p-i-(p-2*j)=2*j-i by omega,y,
    leg_negative (by omega : i+(2*j-i) ≤ p),mul_assoc]

public lemma reduced_entry (u : 0 < i) (h : 2*i ≤ p) (b : 2*j ≤ p)
    (v : i+d ≤ p) (n : ℕ) :
    coeff (entry p (n+1) (p-2*i) (p-2*j)) d =
      ∑ r ∈ ends i d, Forward.factor p (p-2*i) (p-2*r) *
        coeff (entry p n (p-2*r) (p-2*j)) (d-(2*r-i)) := by
  rw [entry_coeff (is_even h),show (p+(p-2*i))/2=p-i by omega]
  let s := (Finset.range (p-i+1)).filter fun k ↦ Even (p+k) ∧ p-i-k ≤ d
  rw [← Finset.sum_subset (show s ⊆ Finset.range (p-i+1) from Finset.filter_subset _ _) ?_]
  · symm
    refine Finset.sum_bij (fun r _ ↦ p-2*r) ?_ ?_ ?_ ?_
    · intro r e
      have y := ends_iff.mp e
      unfold s
      rw [Finset.mem_filter,Finset.mem_range,Nat.even_iff]
      omega
    · intro r e t a l
      have y := ends_iff.mp e
      have w := ends_iff.mp a
      omega
    · intro k e
      simp only [s,Finset.mem_filter,Finset.mem_range,Nat.even_iff] at e
      exact ⟨(p-k)/2,ends_iff.mpr (by omega),by omega⟩
    intro r e
    have y := ends_iff.mp e
    rw [show p-i-(p-2*r)=2*r-i by omega,ite_eq_left (by omega : 2*r-i ≤ d)]
  intro k e l
  split
  next a =>
    have y : ¬ Even (p+k) := fun w ↦ l (Finset.mem_filter.mpr ⟨e,w,a⟩)
    rw [odd_endpoint y (is_even b),mul_zero]
  rw [mul_zero]

public theorem chain_entry (u : 0 < i) (h : 2*i ≤ p) (b : 2*j ≤ p)
    (v : i+d ≤ p) (n : ℕ) :
    coeff (entry p n (p-2*i) (p-2*j)) d = ((2:ℂ)^(p+1))^n * chain (-p) n i j d := by
  induction n generalizing i d with
  | zero =>
    rw [Forward.base,chain,pow_zero,one_mul]
    by_cases y : i=j
    · subst i
      simp only [true_and,coeff,iteratedDeriv_const]
      split
      next l => subst d;norm_num
      simp
    simp only [ite_eq_right (show p-2*j ≠ p-2*i by omega),y,false_and,↓reduceIte]
    exact Forward.zero _
  | succ n ih =>
    rw [reduced_entry u h b v,chain,pow_succ' ((2:ℂ)^(p+1)),Finset.mul_sum]
    refine Finset.sum_congr rfl fun r e ↦ ?_
    have y := ends_iff.mp e
    rw [leg_factor h y.2.1 (by omega),ih y.1 (by omega) (by omega)]
    ring

end TracePair.Transfer

end
end MandelbrotArea.Periods.RadialSum
