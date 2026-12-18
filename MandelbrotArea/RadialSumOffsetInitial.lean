module

public import MandelbrotArea.RadialSumOffsetLog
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
# An elementary summation on both exceptional diagonals
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Offset

open Susceptibility
open LogMean.Post.Laurent (First Double)
open LogMean.Post
open Project (channel allPairs)

public lemma leading : Represents (diagonal 0) (fun z ↦ (1/4:ℂ) * dslope combined 0 z) := by
  refine ⟨fun _ h ↦ analyticAt_const.fun_mul (analytic_combined _ h).dslope,fun n ↦ ?_⟩
  have a := analytic_combined _ at_zero
  rw [Reversion.scale (a.dslope (c:=0)),Reversion.divided a,combined_coeff,diagonal_zero]
  push_cast
  have d := number n
  field_simp

public lemma second :
    Represents (diagonal 1) (fun z ↦ (1/4:ℂ) + (1/4:ℂ) * dslope log 0 z) := by
  refine ⟨fun _ h ↦ analyticAt_const.fun_add
    (analyticAt_const.fun_mul (analytic_log _ h).dslope),fun n ↦ ?_⟩
  have a := analytic_log _ at_zero
  rw [coeff_add analyticAt_const (analyticAt_const.fun_mul (a.dslope (c:=0))),
    Reversion.scale (a.dslope (c:=0)),Reversion.divided a,diagonal_one,
    ← mul_div_cancel_left₀ (coeff log (n+1)) (number n),log_coeff]
  have t : coeff (fun _ ↦ (1/4:ℂ)) n = if n = 0 then 1/4 else 0 := by
    cases n with
    | zero => rw [Reversion.zero,ite_eq_left rfl]
    | succ m => rw [LogMean.Gap.const_coeff,ite_eq_right (by omega)]
  rw [t]
  push_cast
  have v := number n
  split_ifs <;> field_simp <;> ring

public theorem initial (h : z ∈ domain) :
    HasSum (fun n ↦ allPairs n (2*n) * (2*arg z)^n)
      ((2*z+Complex.log (1-z))/(4*arg z)) := by
  have a := leading.sum h.1
  rw [dslope_of_ne _ (arg_ne h),slope_def_field,sub_zero,combined,combined,log,
    undo h.1 h.2.1,branch_zero,initial_log,mul_zero,add_zero,sub_zero] at a
  have b := arg_ne h
  convert a.congr_fun (g:=fun n ↦ allPairs n (2*n) * (2*arg z)^n)
    (fun n ↦ (series_eq_pair 0 n z).symm) using 1
  field_simp

public theorem next (h : z ∈ domain) :
    HasSum (fun n ↦ allPairs n (2*n+1) * (2*arg z)^n)
      (1/4+Complex.log (1-z)/(4*arg z)) := by
  have a := second.sum h.1
  rw [dslope_of_ne _ (arg_ne h),slope_def_field,sub_zero,initial_log,sub_zero,log,
    undo h.1 h.2.1] at a
  have b := arg_ne h
  convert a.congr_fun (g:=fun n ↦ allPairs n (2*n+1) * (2*arg z)^n)
    (fun n ↦ (series_eq_pair 1 n z).symm) using 1
  field_simp

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
