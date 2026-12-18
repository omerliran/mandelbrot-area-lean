module

public import MandelbrotArea.RadialSumLogLaurentScale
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
# Commuting Euler derivatives in the parameter and the movement variable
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

namespace Post.Laurent

local notation "cf" => PowerSeries.coeff

public abbrev First := PowerSeries ℂ
public abbrev Double := PowerSeries First

@[expose] public def left (P : Double) :=
  PowerSeries.mk fun i ↦ (i:First) * cf i P

@[expose] public def right (P : Double) :=
  PowerSeries.mk fun i ↦ euler (cf i P)

public lemma left_coeff (P : Double) (i : ℕ) : cf i (left P) = (i:First) * cf i P := by
  rw [left,PowerSeries.coeff_mk]

public lemma right_coeff (P : Double) (i : ℕ) : cf i (right P) = euler (cf i P) := by
  rw [right,PowerSeries.coeff_mk]

public theorem commute (P : Double) : left (right P) = right (left P) := by
  ext i j
  rw [left_coeff,right_coeff,right_coeff,left_coeff,PowerSeries.coeff_natCast_mul,euler_coeff,
    euler_coeff,PowerSeries.coeff_natCast_mul,mul_left_comm]

public theorem left_mul (P Q : Double) :
    left (P*Q) = left P * Q + P * left Q := by
  apply PowerSeries.ext
  intro i
  rw [left_coeff,map_add,PowerSeries.coeff_mul,PowerSeries.coeff_mul,PowerSeries.coeff_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a h ↦ ?_
  rw [left_coeff,left_coeff,← Finset.mem_antidiagonal.mp h,Nat.cast_add]
  ring

public lemma euler_mul (P Q : First) : euler (P*Q) = euler P * Q + P * euler Q := by
  have t : PowerSeries.derivative (P*Q) =
      P * PowerSeries.derivative Q + Q * PowerSeries.derivative P :=
    PowerSeries.derivative.leibniz _ _
  rw [euler,t,euler,euler]
  ring

public lemma euler_sum {ι : Type} (s : Finset ι) (u : ι → First) :
    euler (∑ i ∈ s, u i) = ∑ i ∈ s, euler (u i) := by
  simp only [euler,map_sum,Finset.mul_sum]

public theorem right_mul (P Q : Double) :
    right (P*Q) = right P * Q + P * right Q := by
  apply PowerSeries.ext
  intro i
  rw [right_coeff,map_add,PowerSeries.coeff_mul,PowerSeries.coeff_mul,PowerSeries.coeff_mul,
    euler_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [right_coeff,right_coeff,euler_mul]

public theorem compatibility {J A B : Double} (d : J ≠ 0)
    (u : A*J = right J) (v : B*J = left J) :
    left A = right B := by
  have e := commute J
  rw [← u,← v,left_mul,right_mul,← v,← u] at e
  apply mul_right_cancel₀ d
  linear_combination e

end Post.Laurent

end LogMean

end
end MandelbrotArea.Periods.RadialSum
