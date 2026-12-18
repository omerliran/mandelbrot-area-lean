module

public import MandelbrotArea.RadialSumLogPostScale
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
# The geometric main term and its exact logarithmic derivative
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

public lemma origin_pos (n : ℕ) : pos 0 (n+1) = 1 := by simp [pos]

public lemma origin_factor (n : ℕ) : factor 0 1 (n+1) = 2 := by
  rw [factor,origin_pos,origin_pos]
  norm_num

public lemma origin_step (n : ℕ) : jet 0 1 (n+1+1) = 2 * jet 0 1 (n+1) := by
  rw [jet,origin_factor,mul_comm]

public theorem origin_series : power 0 1 * remove 1 (1/2) = remove 1 (2/3) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff,map_mul,start,remove_constant one_pos,
      remove_constant one_pos,one_mul]
  | succ n =>
    rw [remove_step,← one_mul (remove 1 (2/3)), remove_step]
    simp only [power,PowerSeries.coeff_mk,PowerSeries.coeff_one]
    cases n with
    | zero => norm_num [jet,factor,pos]
    | succ n => norm_num [origin_step]; ring

public theorem origin_amplitude (n : ℕ) :
    amplitude (n+1) 0 1 = (2:ℂ)^(n+1) - (3/2:ℂ)^(n+1) := by
  have e := congrArg (fun U ↦ cf (n+1) (logEuler U)) origin_series
  have b : constantCoeff (power 0 1) ≠ 0 := by rw [start]; exact one_ne_zero
  rw [logEuler_product b (linear_constant _),map_add,log_linear,log_linear] at e
  rw [show ((1:ℂ)/2)⁻¹ = 2 by norm_num,show ((2:ℂ)/3)⁻¹ = 3/2 by norm_num] at e
  rw [amplitude]
  linear_combination e

end Post

end LogMean

end
end MandelbrotArea.Periods.RadialSum
