module

public import MandelbrotArea.RadialSumLogCubicValue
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
# Removing a fixed multiplier from the critical derivative series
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

namespace Post

open PowerSeries
local notation "cf" => PowerSeries.coeff

/-- Relative displacement of the n-th iterate of zero from a fixed point. -/
@[expose] public def gap (c z : ℂ) (n : ℕ) := 1 - point c 0 n / z
@[expose] public def first (c z : ℂ) :=
  PowerSeries.mk (fun n ↦ gap c z n * Susceptibility.reciprocal c n)
@[expose] public def second (c z : ℂ) :=
  PowerSeries.mk (fun n ↦ (gap c z n)^2 * Susceptibility.reciprocal c n)

public lemma orbit (c : ℂ) (n : ℕ) :
    point c 0 (n+1) = critical n c := zero_start c n

public lemma initial (c z : ℂ) : gap c z 0 = 1 := by
  change 1-(0:ℂ)/z = 1
  ring

public lemma first_start (c z : ℂ) : constantCoeff (first c z) = 1 := by
  rw [first,constantCoeff_mk,initial,one_mul,Susceptibility.reciprocal]
  exact inv_one

public lemma second_start (c z : ℂ) : constantCoeff (second c z) = 1 := by
  rw [second,constantCoeff_mk,initial,one_pow,one_mul,Susceptibility.reciprocal]
  exact inv_one

public lemma step (c : ℂ) (n : ℕ) :
    Susceptibility.reciprocal c (n+1) = Susceptibility.reciprocal c n / (2*point c 0 (n+1)) := by
  rw [Susceptibility.reciprocal,Susceptibility.reciprocal,dyn_succ,orbit,mul_inv_rev,div_eq_mul_inv]

public theorem first_eq (a : ∀ n, critical n c ≠ 0) (z : ℂ) :
    first c z = series c * remove 1 (2*z) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff,first_start,map_mul,series_start,
      remove_constant one_pos,one_mul]
  | succ n =>
    rw [first,PowerSeries.coeff_mk,remove_step,series,PowerSeries.coeff_mk,
      PowerSeries.coeff_mk,step,gap]
    have t : point c 0 (n+1) ≠ 0 := by rw [orbit]; exact a n
    rw [sub_mul,one_mul,sub_right_inj,div_eq_mul_inv,div_eq_mul_inv,
      div_eq_mul_inv (Susceptibility.reciprocal c n),mul_inv,mul_inv]
    field_simp

public lemma transfer_step (t : critical n c ≠ 0) (h : z^2+c = z) (b : z ≠ 0) :
    gap c z (n+1) * Susceptibility.reciprocal c (n+1) - gap c z n * Susceptibility.reciprocal c n =
      gap c z (n+1)^2 * Susceptibility.reciprocal c (n+1) - gap c z n ^2 * Susceptibility.reciprocal c n / 2 := by
  have s : point c 0 (n+1) ≠ 0 := by rwa [orbit]
  have d : z-point c 0 (n+1) = z^2-(point c 0 n)^2 := by
    rw [point_step,quad]
    linear_combination -h
  rw [step,gap,gap]
  field_simp
  linear_combination point c 0 (n+1) * Susceptibility.reciprocal c n * d

public theorem transfer (a : ∀ n, critical n c ≠ 0) (h : z^2+c = z) (b : z ≠ 0) :
    first c z * remove 1 1 = second c z * remove 1 2 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff,map_mul,map_mul,first_start,second_start,
      remove_constant one_pos,remove_constant one_pos]
  | succ n =>
    rw [remove_step,remove_step,div_one]
    simp only [first,second,PowerSeries.coeff_mk]
    exact transfer_step (a n) h b

public theorem factorization (a : ∀ n, critical n c ≠ 0) (h : z^2+c = z) (b : z ≠ 0) :
    series c * remove 1 (2*z) * remove 1 1 = second c z * remove 1 2 := by
  rw [← first_eq a,transfer a h b]

public lemma linear_constant (z : ℂ) : constantCoeff (remove 1 z) ≠ 0 := by
  rw [remove_constant one_pos]; exact one_ne_zero

public lemma log_linear (z : ℂ) (n : ℕ) :
    cf (n+1) (logEuler (remove 1 z)) = -z⁻¹^(n+1) := by
  have h := contribution one_pos z n
  simpa only [one_mul,Nat.cast_one,neg_div,one_div,inv_pow] using h

public theorem log_factorization (a : ∀ n, critical n c ≠ 0) (h : z^2+c = z)
    (b : z ≠ 0) (n : ℕ) :
    cf (n+1) (logEuler (second c z)) =
      Susceptibility.trace (n+1) c - (2*z)⁻¹^(n+1) - 1 + (2:ℂ)⁻¹^(n+1) := by
  have d : constantCoeff (series c) ≠ 0 := by rw [series_start]; exact one_ne_zero
  have v : constantCoeff (second c z) ≠ 0 := by rw [second_start]; exact one_ne_zero
  have k : constantCoeff (series c * remove 1 (2*z)) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero d (linear_constant _)
  have t := congrArg (fun U ↦ cf (n+1) (logEuler U)) (factorization a h b)
  rw [logEuler_product k (linear_constant _),logEuler_product d (linear_constant _),
    logEuler_product v (linear_constant _),map_add,map_add,map_add,
    log_linear,log_linear,log_linear,inv_one,one_pow] at t
  rw [Susceptibility.trace]
  linear_combination -t

end Post

end LogMean

end
end MandelbrotArea.Periods.RadialSum
