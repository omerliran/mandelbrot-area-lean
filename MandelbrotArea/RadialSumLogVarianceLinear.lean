module

public import MandelbrotArea.RadialSumLogVarianceCost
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
# The first affine coefficient of the variance vector in logarithms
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

namespace Variance

@[expose] public def linear (n : ℕ) := direction n * crossSum n

public lemma linear_eq (i : ℕ) : linear (i+1) =
    3/44 * (logTerm (1/2) i - 8*logTerm (1/4) i + 16*logTerm (1/8) i +
      7*oddPart (logTerm (1/4)) i - 18*oddPart (logTerm (1/8)) i) +
      3/176 * oddPart (geo (1/4)) i - if i = 0 then 3/704 else 0 := by
  by_cases s : i = 0
  · subst i
    norm_num [linear,direction,count_real,crossSum,oddPart,geo,logTerm]
  have a := geo_power i 1
  have b := geo_power i 2
  have c := geo_power i 3
  norm_num at a b c
  by_cases t : 2 ∣ i+1
  · have h : ¬ (2 < i+1 ∧ ¬ 2 ∣ i+1) := by omega
    simp only [linear,direction,crossSum,ite_eq_right h,ite_eq_right s,mean,count_real,oddPart,
      ite_eq_left t,logTerm,a,b,c,inv_pow]
    push_cast
    field_simp
    ring
  have d : 2 < i+1 ∧ ¬ 2 ∣ i+1 := by omega
  have y : ((row (i+1)).card:ℝ) ≠ 0 := by exact_mod_cast (row_positive d.1).ne'
  have z : ((row (i+1)).card:ℝ) = 2^(i+1)/2 - 1 := by rw [count_real,ite_eq_right t,sub_zero]
  simp only [linear,direction,crossSum,ite_eq_left d,ite_eq_right s,lensMean,delta,mean,
    oddPart,ite_eq_right t,logTerm,geo,a,b,c,inv_pow]
  push_cast
  field_simp
  rw [z]
  ring

@[expose] public def response := 3/44 *
  (logAll (1/2) - 8*logAll (1/4) + 16*logAll (1/8) +
    7*logOdd (1/4) - 18*logOdd (1/8)) + 1/3520

public theorem linear_sum : HasSum linear response := by
  have a := log_sum (by norm_num : |(1/2:ℝ)| < 1)
  have b := log_sum (by norm_num : |(1/4:ℝ)| < 1)
  have c := log_sum (by norm_num : |(1/8:ℝ)| < 1)
  have f := log_odd (by norm_num : |(1/4:ℝ)| < 1)
  have g := log_odd (by norm_num : |(1/8:ℝ)| < 1)
  have h := geo_odd (by norm_num : |(1/4:ℝ)| < 1)
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one,show linear 0 = 0 by simp [linear,direction,row,periods],sub_zero]
  have t := ((((((a.sub (b.mul_left 8)).add (c.mul_left 16)).add (f.mul_left 7)).sub
    (g.mul_left 18)).mul_left (3/44)).add (h.mul_left (3/176))).sub
      (hasSum_ite_eq (0:ℕ) (3/704:ℝ))
  convert t using 1
  · exact funext linear_eq
  unfold response
  ring

@[expose] public def beta := response / (79/4760)
@[expose] public def target (n : ℕ) := beta * direction n
@[expose] public def reward := response^2 / (79/4760)

public theorem reward_pos : 0 < reward := by
  have a : 0 < response := by
    rw [← linear_sum.tsum_eq]
    refine linear_sum.summable.tsum_pos ?_ 3 ?_
    · intro i
      unfold linear direction crossSum lensMean delta mean
      split_ifs <;> positivity
    have t := row_positive (by decide : 2 < 3)
    unfold linear direction crossSum lensMean delta mean
    split_ifs <;> positivity
  unfold reward
  positivity

public theorem projection : HasSum (gain target) reward := by
  have e := (linear_sum.mul_left (2*beta)).sub (cost_sum.mul_left (beta^2))
  convert e using 1
  · funext n
    unfold gain target linear cost
    ring
  unfold reward beta
  ring

public theorem projects : π * reward ≤ ∑' n, π * Test.variation lens lensMean n :=
  extracted projection

@[expose] public def remaining (n : ℕ) :=
  π * (Test.variation lens lensMean n - gain target n)

public theorem remaining_nonneg : 0 ≤ ∑' n, remaining n := by
  rw [show (∑' n, remaining n) = _ from (residual_sum projection).tsum_eq]
  exact ge_of_tendsto (residual_sum projection).tendsto_sum_nat
    (.of_forall fun n ↦ residual_nonneg target n)

public theorem area : volume.real attracting =
    7*π/16 + π*(lensValue + reward) + (∑' n, remaining n) +
      ∑' U, Test.leftover lens U := by
  rw [lens_area,show (∑' n, remaining n) = _ from (residual_sum projection).tsum_eq,
    (Test.variances lens_admissible lens_mean lens_total).tsum_eq]
  ring

public theorem unweighted :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * ((7*π/16 + π*(lensValue + reward) + (∑' n, remaining n) +
        ∑' U, Test.leftover lens U : ℝ) : ℂ) := by
  have e := moment_zero
  simp only [moment,pow_zero,one_mul] at e
  rw [e,area]

end Variance

end LogMean

end
end MandelbrotArea.Periods.RadialSum
