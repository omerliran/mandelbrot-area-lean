module

public import MandelbrotArea.RadialSumLogPotentialResolvent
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
# Exact coefficients at the Chebyshev parameter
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

namespace Post.Potential

open PowerSeries

public lemma values_tip (n : ℕ) : critical (n+1) (-2) = 2 := by
  induction n with
  | zero => norm_num [critical]
  | succ n ih => change critical (n+1) (-2)^2+(-2)=2; rw [ih]; norm_num

public theorem legal_tip : legal (-2) := by
  intro a d
  obtain ⟨n,t⟩ := a.property
  rw [← d] at t
  cases n with
  | zero => norm_num [critical] at t
  | succ n => rw [values_tip] at t; norm_num at t

public lemma tip_series : series (-2) * remove 1 4 = remove 1 2 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff,map_mul,series_start,
      remove_constant one_pos,remove_constant one_pos,one_mul]
  | succ n =>
    rw [remove_step,← one_mul (remove 1 2), remove_step]
    simp only [series,PowerSeries.coeff_mk,PowerSeries.coeff_one,Susceptibility.reciprocal]
    cases n with
    | zero =>
      rw [dyn_succ,show critical 0 (-2) = -2 from rfl,show dyn (-2) 0 = 1 from rfl]
      norm_num
    | succ n =>
      rw [dyn_succ,values_tip,mul_inv_rev]
      norm_num
      ring

public theorem tip_trace (n : ℕ) :
    Susceptibility.trace (n+1) (-2) = (4:ℂ)⁻¹^(n+1) - (2:ℂ)⁻¹^(n+1) := by
  have e := congrArg (fun U ↦ PowerSeries.coeff (n+1) (logEuler U)) tip_series
  have b : constantCoeff (series (-2)) ≠ 0 := by rw [series_start]; exact one_ne_zero
  rw [logEuler_product b (linear_constant _),map_add,log_linear,log_linear] at e
  rw [Susceptibility.trace]
  linear_combination e

public theorem tip_combined (n : ℕ) :
    Gap.combined n (-2) = -(2:ℂ)⁻¹^(n+1) - (-2:ℂ)⁻¹^(n+1) := by
  rw [critical_formula legal_tip (a:=-1) (by norm_num) (by norm_num),
    tip_trace,show 2*(-1:ℂ) = -2 by norm_num,
    show 2*(1-(-1:ℂ)) = 4 by norm_num]
  ring

@[expose] public def tipLog (z : ℂ) :=
  potential (-2) z + (-1)*logLine (-1/2) z + (-1)*logLine (1/4) z

public lemma tip_analytic : AnalyticAt ℂ tipLog 0 :=
  ((potential_analytic (by norm_num : (-2:ℂ) ≠ 0)).fun_add
    (analyticAt_const.fun_mul (line_analytic _))).fun_add
      (analyticAt_const.fun_mul (line_analytic _))

public theorem tip_coeff (n : ℕ) : sumAt (-2) n = MandelbrotArea.coeff tipLog n := by
  cases n with
  | zero =>
    rw [Reversion.zero]
    norm_num [sumAt,tipLog,potential,shift,source_zero,logLine]
  | succ n =>
    have p : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply mul_left_cancel₀ p
    have a := potential_analytic (by norm_num : (-2:ℂ) ≠ 0)
    have b := (analyticAt_const (v:=(-1:ℂ))).fun_mul (line_analytic (-1/2))
    have d := (analyticAt_const (v:=(-1:ℂ))).fun_mul (line_analytic (1/4))
    unfold tipLog
    rw [coefficient legal_tip,tip_combined,coeff_add (a.fun_add b) d,coeff_add a b,
      Reversion.scale (line_analytic _),Reversion.scale (line_analytic _),
      mul_add,mul_add,mul_left_comm _ (-1:ℂ),line_coeff,mul_left_comm _ (-1:ℂ),line_coeff]
    have v : (1/4:ℂ)^(n+1) = ((-2:ℂ)⁻¹^(n+1))^2 := by
      rw [← pow_mul,mul_comm (n+1),pow_mul,show ((-2:ℂ)⁻¹)^2 = 1/4 by norm_num]
    rw [v,show (-1/2:ℂ) = (-2:ℂ)⁻¹ by norm_num]
    ring

end Post.Potential

end LogMean

end
end MandelbrotArea.Periods.RadialSum
