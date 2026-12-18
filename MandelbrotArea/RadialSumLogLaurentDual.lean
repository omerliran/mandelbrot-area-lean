module

public import MandelbrotArea.RadialSumLogLaurentNumerator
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
# Rational parameter derivative of the scaled critical series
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

public lemma part_zero (z : ℂ) : part 0 z = (1-3/2*z)/(1-2*z) := by
  rw [part]
  norm_num [numerator,Finset.sum_range_succ,initial,Reversion.zero,sequence,jet,factor,pos,root_zero]
  ring

public lemma part_ne (b : z ∈ zone) : part 0 z ≠ 0 := by
  rw [part_zero]
  exact div_ne_zero (shift_ne b) (Inverted.ne_two b)

@[expose] public def dual (m : ℕ) (z : ℂ) : ℂ :=
  ((m:ℂ)*part m z - ∑ i : Fin m, dual i.val z * part (m-i.val) z) / part 0 z
termination_by m
decreasing_by exact i.isLt

public lemma dual_analytic (m : ℕ) : AnalyticOnNhd ℂ (dual m) zone := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro z a
    conv => arg 2; ext c; rw [dual]
    exact ((analyticAt_const.fun_mul (part_analytic _ _ a)).fun_sub
      (Finset.analyticAt_fun_sum _ fun i _ ↦
        (ih i.val i.isLt _ a).fun_mul (part_analytic _ _ a))).fun_div (part_analytic _ _ a)
      (part_ne a)

public theorem dual_eq (m : ℕ) (b : z ∈ zone) :
    ∑ i ∈ Finset.range (m+1), dual i z * part (m-i) z = (m:ℂ) * part m z := by
  have e := dual.eq_1 m z
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ dual i z * part (m-i) z),eq_div_iff (part_ne b)] at e
  rw [Finset.sum_range_succ,Nat.sub_self,e,add_sub_cancel]

@[expose] public def dualSeries : Double :=
  PowerSeries.mk fun j ↦ PowerSeries.mk (coeff (dual j))

public theorem dual_formal : dualSeries * orbit = left orbit := by
  ext m n
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_sum,
    left_coeff,PowerSeries.coeff_natCast_mul,part_series,PowerSeries.coeff_mk]
  let H (i : ℕ) (z : ℂ) := dual i z * part (m-i) z
  have t : (fun z ↦ ∑ i ∈ Finset.range (m+1), H i z) =ᶠ[𝓝 0] fun z ↦ (m:ℂ)*part m z := by
    filter_upwards [zone_open.eventually_mem inside_zero] with z b
    exact dual_eq m b
  have a (i : ℕ) : AnalyticAt ℂ (H i) 0 :=
    (dual_analytic i _ inside_zero).fun_mul (part_analytic _ _ inside_zero)
  rw [← Reversion.scale (part_analytic m _ inside_zero),← coeff_congr t n,
    sum_coeff _ H (fun i _ ↦ a i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold H
  rw [dualSeries,PowerSeries.coeff_mk,part_series,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_mul (dual_analytic _ _ inside_zero) (part_analytic _ _ inside_zero)]
  simp only [PowerSeries.coeff_mk]

public theorem trace_coeff (m n : ℕ) :
    (m:ℂ) * coeff (trace n) m = (n:ℂ) * coeff (dual m) n := by
  have t := compatibility nonzero response_eq dual_formal
  have e := congrArg (fun P : Double ↦ cf n (cf m P)) t
  rw [left_coeff,PowerSeries.coeff_natCast_mul,response,collect_eq,right_coeff,euler_coeff,
    dualSeries,PowerSeries.coeff_mk,PowerSeries.coeff_mk] at e
  exact e

end Post.Laurent

end LogMean

end
end MandelbrotArea.Periods.RadialSum
