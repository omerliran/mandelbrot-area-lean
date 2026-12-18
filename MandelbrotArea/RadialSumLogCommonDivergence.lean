module

public import MandelbrotArea.RadialSumLogCommonDamped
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
# The incoming inverse-square velocities do not give an unordered sum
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

public theorem on_primes (j : ℕ) (h : q.Prime) :
    speed j q - (j+1:ℂ)*incomingValue j q = speed j 1 / q := by
  have a := balance j q
  have y : signed j 1 = speed j 1 := by simpa using balance j 1
  rw [h.divisors,Finset.sum_insert (by simp [h.ne_one.symm]),Finset.sum_singleton,y,
    regroup] at a
  rw [eq_div_iff (by exact_mod_cast h.ne_zero)]
  linear_combination -a

public lemma speed_summable (j : ℕ) : Summable (speed j) := by
  obtain ⟨B,t,y⟩ := speed_bound j
  have a := (summable_pow_mul_geometric_of_norm_lt_one 1
    (r:=(3/4:ℝ)) (by norm_num)).mul_right B
  simp only [pow_one] at a
  exact a.of_norm_bounded_eventually
    ((Nat.cofinite_eq_atTop.symm ▸ (eventually_gt_atTop 0)).mono y)

public theorem obstruction (d : speed j 1 ≠ 0) :
    ¬ Summable (fun q ↦ incomingValue j q) := by
  intro t
  have s := (((speed_summable j).sub (t.mul_left (j+1:ℂ))).subtype
    Nat.Prime).mul_left (speed j 1)⁻¹
  apply Nat.Primes.not_summable_one_div
  apply Complex.summable_ofReal.mp
  refine s.congr fun q ↦ ?_
  simp only [comp_apply,on_primes j q.property]
  rw [← mul_div_assoc,inv_mul_cancel₀ d]
  push_cast
  rfl

public theorem reciprocal_obstruction : ¬ Summable (fun q ↦ incomingValue 0 q) :=
  obstruction (by rw [reciprocal_speed one_pos]; norm_num)

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
