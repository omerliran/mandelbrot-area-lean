module

public import MandelbrotArea.RadialSumLogCommonIncoming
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
# A closed formula for the first incoming derivative test
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Common

open Gap

public theorem initial_formula (q : ℕ) (z : ℂ) :
    rotationFormula 0 q z = -(((z/2)^q)^2 / (1-(z/2)^q)) := by
  have r : aggregate 0 1 (q*1) = 0 := by simp [aggregate]
  rw [rotationFormula,show 0+2=2 by rfl,Finset.sum_range_succ,Finset.sum_range_one,Nat.mul_zero,
    empty,zero_mul,r,zero_mul,zero_add,zero_sub,sectionValue,pow_mul,mul_one_div]

public theorem reciprocal_speed (h : 0 < q) :
    speed 0 q = -(q:ℂ) * (2^(q+1)-1) / (2^q * (2^q-1)^2) := by
  have a : HasDerivAt (fun z : ℂ ↦ (z/2)^q) ((q:ℂ) / 2^q) 1 := by
    refine (((hasDerivAt_id' (1:ℂ)).div_const 2).fun_pow q).congr_deriv ?_
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [Nat.succ_eq_add_one,Nat.add_sub_cancel,pow_succ]
    field_simp
    rw [← mul_pow]
    norm_num
  have t : 1 < (2:ℝ)^q := one_lt_pow₀ (by norm_num) h.ne'
  have y : (2:ℂ)^q ≠ 1 := by exact_mod_cast t.ne'
  have d : (1:ℂ) - (1/2)^q ≠ 0 := by
    rw [sub_ne_zero,one_div,inv_pow,ne_comm]
    exact mt inv_eq_one.mp y
  have b := ((a.fun_pow 2).div (a.const_sub 1) d).neg
  rw [speed,show rotationFormula 0 q = _ from funext (initial_formula q)]
  refine (b.congr_deriv ?_).deriv
  simp only [one_div,inv_pow,Nat.cast_ofNat,Nat.reduceSub,pow_one,pow_succ _ q]
  field_simp
  ring

public theorem reciprocal_incoming (h : 1 < q) :
    HasSum (fun p ↦ incoming 0 p q)
      ((∑ d ∈ q.divisors, mu (q/d) *
        (d * (-(d:ℂ) * (2^(d+1)-1) / (2^d * (2^d-1)^2)))) / (q:ℂ)) := by
  have a := incoming_sum 0 h
  rw [incomingValue,Nat.cast_zero,zero_add,mul_one] at a
  convert a using 2
  exact Finset.sum_congr rfl fun d b ↦ by rw [reciprocal_speed (divisor_pos b)]

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
