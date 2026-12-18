module

public import MandelbrotArea.RadialSumLogCubicRows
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
# The positive remainder after linearizing every cubed modulus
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

namespace Cubic

/-- A smooth part of the complete row mean, with its odd correction omitted. -/
@[expose] public def main (n : ℕ) := 18/11 * mean n

@[expose] public def principal (n : ℕ) := ((row n).card:ℝ) * main n ^ 3
@[expose] public def odd (n : ℕ) := 3 * main n ^ 2 * delta n
@[expose] public def mass (n : ℕ) := principal n + odd n

public lemma tangent (a : 0 ≤ x) (z : ℂ) : 3*x^2*z.re - 2*x^3 ≤ ‖z‖^3 := by
  have h := mul_nonneg (sq_nonneg (‖z‖-x)) (by positivity : 0 ≤ ‖z‖+2*x)
  have d := mul_le_mul_of_nonneg_left (Complex.re_le_norm z) (sq_nonneg x)
  linarith

public lemma tangent_sum (n : ℕ) : (∑ U ∈ row n,
    (3*main n ^ 2 * (Test.channel lens n U).re - 2*main n ^ 3)) = mass n := by
  have e := congrArg Complex.re (lens_sum n)
  norm_num [Complex.re_sum,Complex.mul_re,Complex.mul_im] at e
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,e,Finset.sum_const,nsmul_eq_mul,
    mass,principal,odd,main]
  ring

public theorem mass_le (n : ℕ) : mass n ≤ cube n := by
  rw [← tangent_sum,cube]
  exact Finset.sum_le_sum fun _ _ ↦ tangent (by unfold main mean; positivity) _

public lemma mass_nonneg (n : ℕ) : 0 ≤ mass n := by
  unfold mass principal odd main mean delta
  split_ifs <;> positivity

public lemma mass_three : 0 < mass 3 := by
  have t := row_positive (by decide : 2 < 3)
  unfold mass principal odd main mean delta
  split_ifs <;> positivity

end Cubic

end LogMean

end
end MandelbrotArea.Periods.RadialSum
