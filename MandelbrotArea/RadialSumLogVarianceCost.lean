module

public import MandelbrotArea.RadialSumLogVarianceElementary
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
# Closed norm of the affine projection direction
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

@[expose] public def direction (n : ℕ) := ((row n).card:ℝ) * (1/4)^n

@[expose] public def cost (n : ℕ) := ((row n).card:ℝ) * direction n ^ 2

public lemma count_real (i : ℕ) :
    ((row (i+1)).card:ℝ) = 2^(i+1)/2 - 1 - if 2 ∣ i+1 then 1 else 0 := by
  have a := count_formula (Nat.succ_pos i)
  have b : ((row (i+1)).card:ℝ) + 1 + (if 2 ∣ i+1 then 1 else 0) = 2^i := by
    rw [Nat.succ_eq_add_one,Nat.add_sub_cancel] at a
    split_ifs at * <;> exact_mod_cast a
  rw [pow_succ]
  linarith

public lemma geo_power (i j : ℕ) :
    ((1:ℝ)/2^j)^(i+1) = ((2:ℝ)^(i+1))⁻¹^j := by
  rw [one_div,inv_pow,inv_pow,← pow_mul,← pow_mul,mul_comm]

public lemma cost_eq (i : ℕ) : cost (i+1) =
    1/8 * geo (1/2) i - 3/2 * geo (1/4) i + 6 * geo (1/8) i - 8 * geo (1/16) i +
    3/4 * oddPart (geo (1/4)) i - 9/2 * oddPart (geo (1/8)) i +
      7 * oddPart (geo (1/16)) i := by
  have a := geo_power i 1
  have b := geo_power i 2
  have c := geo_power i 3
  have d := geo_power i 4
  norm_num at a b c d
  simp only [cost,direction,count_real,oddPart,geo,a,b,c,d]
  split_ifs <;> field_simp <;> ring

public theorem cost_sum : HasSum cost (79/4760) := by
  have a := geo_sum (by norm_num : |(1/2:ℝ)| < 1)
  have b := geo_sum (by norm_num : |(1/4:ℝ)| < 1)
  have c := geo_sum (by norm_num : |(1/8:ℝ)| < 1)
  have d := geo_sum (by norm_num : |(1/16:ℝ)| < 1)
  have f := geo_odd (by norm_num : |(1/4:ℝ)| < 1)
  have g := geo_odd (by norm_num : |(1/8:ℝ)| < 1)
  have h := geo_odd (by norm_num : |(1/16:ℝ)| < 1)
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one,show cost 0 = 0 by simp [cost,row,periods],sub_zero]
  have t := ((((((a.mul_left (1/8)).sub (b.mul_left (3/2))).add (c.mul_left 6)).sub
    (d.mul_left 8)).add (f.mul_left (3/4))).sub (g.mul_left (9/2))).add (h.mul_left 7)
  convert t using 1
  · exact funext cost_eq
  norm_num

end Variance

end LogMean

end
end MandelbrotArea.Periods.RadialSum
