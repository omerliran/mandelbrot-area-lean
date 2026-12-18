module

public import MandelbrotArea.RadialSumLogLensMean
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
# Summing the cross term on odd total orders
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

@[expose] public def oddIndex (m : ℕ) := 2*(m+1)+1

public lemma odd_injective : Function.Injective oddIndex := by
  intro i j h
  unfold oddIndex at h
  omega

public lemma delta_support (h : n ∉ range oddIndex) : delta n = 0 := by
  rw [delta,ite_eq_right]
  intro b
  exact h ⟨n/2 - 1,by unfold oddIndex; omega⟩

public lemma delta_odd (m : ℕ) : delta (oddIndex m) = 9/88 * (2:ℝ)⁻¹^(oddIndex m) := by
  rw [delta,ite_eq_left]
  unfold oddIndex
  omega

public lemma odd_count (m : ℕ) : ((row (oddIndex m)).card:ℝ) = (4:ℝ)^(m+1)-1 := by
  have e := count_formula (by unfold oddIndex; omega : 0 < oddIndex m)
  rw [ite_eq_right (by unfold oddIndex; omega : ¬ 2 ∣ oddIndex m),
    add_zero,show oddIndex m - 1 = 2*(m+1) by unfold oddIndex; omega,pow_mul] at e
  rw [eq_sub_iff_add_eq]
  exact_mod_cast e

public lemma square_scale (n : ℕ) : ((2:ℝ)⁻¹^n)^2 = (1/4:ℝ)^n := by
  rw [← pow_mul,mul_comm n,pow_mul]; norm_num

public theorem odd_log :
    HasSum (fun m ↦ (1/4:ℝ)^(oddIndex m) / oddIndex m)
      (Real.log (5/3)/2 - 1/4) := by
  have e := (hasSum_nat_add_iff' 1).mpr
    (Real.hasSum_log_sub_log_of_abs_lt_one (show |(1/4:ℝ)| < 1 by norm_num))
  rw [Finset.sum_range_one,← Real.log_div (by norm_num) (by norm_num),
    show (1+1/4:ℝ)/(1-1/4) = 5/3 by norm_num] at e
  have y := e.div_const 2
  convert y using 1
  · funext m
    unfold oddIndex
    push_cast
    ring
  · push_cast; ring

public theorem cross :
    HasSum (fun n ↦ 36/11 * mean n * delta n)
      (243/968 * (Real.log (5/3)/2 - 1/4)) := by
  apply (odd_injective.hasSum_iff (fun n h ↦ by rw [delta_support h,mul_zero])).mp
  refine (odd_log.mul_left (243/968)).congr_fun fun m ↦ ?_
  rw [comp_apply,mean,delta_odd,← square_scale]
  ring

end LogMean

end
end MandelbrotArea.Periods.RadialSum
