module

public import MandelbrotArea.RadialSumDeformSeries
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
# Scale independent cutoff for the inverse powers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Deform

open Susceptibility
open Lauricella (K)
open Rotation

variable {u v : ℂ}

@[expose] public def boundary (j n : ℕ) (s : ℂ) :=
  ∑ p ∈ n.divisors, Rotation.coefficient p (n/p) * (Rotation.scale j * polar j p (n/p) (s^p))

public theorem group_sum (j n : ℕ) (t : Inside a) (h : ‖v‖ = 1) :
    HasSum (fun k : ℕ ↦ (Rotation.weight n:ℂ) * Rotation.scale j *
      (argument a v ^ (n*k) * k * combined j n k))
      (moment n (inverseMoment j) a v - boundary j n (argument a v)) := by
  have d (p : ℕ) (e : p ∈ n.divisors) : 0 < n/p :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp e).2)
      (Nat.dvd_of_mem_divisors e)) (divisor_pos e)
  have y (p : ℕ) (e : p ∈ n.divisors) :=
    (inverse_series j p (t.pow p) (show ‖v^p‖ = 1 by rw [norm_pow,h,one_pow]) (d p e)).mul_left
      (Rotation.coefficient p (n/p))
  rw [moment,boundary,← Finset.sum_sub_distrib]
  have u (p : ℕ) (_ : p ∈ n.divisors) :
      Rotation.coefficient p (n/p) * (kernel p (n/p) (inverseMoment j) (a^p) (v^p)
        - baseline p (inverseMoment j) (a^p)) -
        Rotation.coefficient p (n/p) * (Rotation.scale j * polar j p (n/p) (argument a v^p)) =
      Rotation.coefficient p (n/p) * (kernel p (n/p) (inverseMoment j) (a^p) (v^p)
        - Rotation.scale j * polar j p (n/p) (argument (a^p) (v^p))) := by
    rw [argument_pow,inverse_base j p (t.pow p),sub_zero,mul_sub]
  rw [Finset.sum_congr rfl u]
  refine (hasSum_sum y).congr_fun fun k ↦ ?_
  rw [combined,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p e ↦ ?_
  have b : (↑(n/p):ℂ) ≠ 0 := by exact_mod_cast (d p e).ne'
  rw [coupled,Rotation.coefficient,argument_pow,← pow_mul,← mul_assoc p (n/p),
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors e),Nat.cast_mul]
  field_simp

public theorem inverse_support (t : Inside a) (y : ‖v‖ = 1) (h : cutoff j < n) :
    moment n (inverseMoment j) a v = 0 := by
  have b : j+1 < n := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)) h
  have e : boundary j n (argument a v) = 0 := by
    refine Finset.sum_eq_zero fun p l ↦ ?_
    have u : j+1 < p*(n/p) := by rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors l)]
    rw [polar_support p u,mul_zero,mul_zero]
  have z := group_sum j n t y
  rw [e,sub_zero] at z
  refine z.unique (hasSum_zero.congr_fun fun k ↦ ?_)
  rcases Nat.eq_zero_or_pos k with rfl|l
  · simp
  rw [Rotation.finite l h,mul_zero,mul_zero]

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
