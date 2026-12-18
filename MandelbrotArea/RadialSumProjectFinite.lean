module

public import MandelbrotArea.RadialSumProjectRows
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
# Exact termination of the all-period trace on every fixed polynomial
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Project

open Susceptibility
open Lauricella (K)

open Polynomial

public lemma channel_eq (n j : ℕ) :
    channel n j = (if n ≤ j then coeff (leading n) (j-n) else 0) / (n+1:ℂ) := by
  have h : AnalyticAt ℂ (leading n) 0 :=
    extract_analytic (B:=reversed) (fun _ ↦ rfl) reversed_at _
  change coeff (fun z ↦ z^(n+1) * leading n z) (j+1) / (n+1:ℂ) = _
  simp only [coeff_shift h,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]

public lemma channel_early (h : j < n) : channel n j = 0 := by
  rw [channel_eq,ite_eq_right (not_le.mpr h),zero_div]

public lemma channel_initial (n : ℕ) :
    channel n n = (-1 / (-2:ℂ)^(n+1))/(n+1:ℂ) := by
  rw [channel_eq,ite_eq_left le_rfl,Nat.sub_self,Reversion.zero,leading_zero]

public theorem early (h : j < 2*n) : allPairs n j = 0 := by
  rw [allPairs,mix]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases t : i < n
  · rw [channel_early t,mul_zero,zero_mul]
  rw [channel_early (show j-i < n by omega),mul_zero]

public theorem first (n : ℕ) :
    allPairs n (2*n) = ((2*n).choose n:ℂ) / (4*2^n*(n+1:ℂ)^2) := by
  rw [allPairs,mix,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega)),
    show 2*n-n=n by omega,channel_initial]
  · have h : Split.weight*(1-Split.weight) = 2 := by linear_combination -Split.relation
    rw [mul_assoc _ (Split.weight^n),← mul_pow,h]
    have e : (-2:ℂ)^(n+1)*(-2:ℂ)^(n+1) = 4*2^n*2^n := by
      rw [← mul_pow,show (-2:ℂ)*-2=2*2 by norm_num,mul_pow,pow_succ]
      ring
    field_simp
    linear_combination -((2*n).choose n:ℂ)*e
  intro i r h
  rw [Finset.mem_range] at r
  by_cases t : i < n
  · rw [channel_early t,mul_zero,zero_mul]
  rw [channel_early (show 2*n-i < n by omega),mul_zero]

public theorem fixed {P : ℂ[X]} (h : P.natDegree < 2*n) :
    evaluate P (allPairs n) = 0 := by
  rw [evaluate]
  refine Finset.sum_eq_zero fun j t ↦ ?_
  rw [early (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp t)) h),mul_zero]

public theorem finite (P : ℂ[X]) :
    HasSum (fun n ↦ evaluate P (allPairs n))
      (∑ n ∈ Finset.range (P.natDegree/2 + 1), evaluate P (allPairs n)) := by
  apply hasSum_sum_of_ne_finset_zero
  intro n h
  rw [Finset.mem_range] at h
  exact fixed (by omega)

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
