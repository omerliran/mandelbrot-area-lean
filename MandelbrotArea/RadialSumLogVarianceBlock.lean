module

public import MandelbrotArea.RadialSumLogVarianceTransform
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
# The first affine image of the variance vector on each period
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

public lemma mean_block (t : 2 < p) (d : ℕ → ℂ) (i : ℕ) :
    ∑ U ∈ Collar.block p, transform (multiplier U) d i = d i * (mu p/3) := by
  have a : (i+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  unfold transform
  rw [← Finset.sum_div,Finset.sum_comm]
  simp_rw [← Finset.mul_sum, multiplier_sum t]
  rw [Finset.sum_eq_single i]
  · rw [Nat.sub_self,ite_eq_left rfl,mul_assoc,mul_div_cancel_left₀ _ a]
  · intro j h e
    have y := Finset.mem_range.mp h
    rw [ite_eq_right (by omega : i-j ≠ 0),mul_zero]
  simp

@[expose] public def mixed (U : ↑components) (w : ℂ) :=
  Test.rate lens U w * multiplier U w

public lemma transform_entry (t : 1 < period U) (i : ℕ) :
    transform (multiplier U) (Test.entry lens U) i = coeff (mixed U) i / (i+1:ℂ) := by
  have a : AnalyticAt ℂ (multiplier U) 0 := (affine_admissible U t).an
  have b : AnalyticAt ℂ (Test.rate lens U) 0 :=
    (lens_admissible U t).an.fun_mul (analyticChart U (by simp : ‖(0:ℂ)‖ < 1)).deriv
  unfold mixed transform
  rw [coeff_mul b a]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Test.entry,mul_div_cancel₀ _ (show (j+1:ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero j)]

public theorem mixed_coeff (t : 1 < period U) (i : ℕ) :
    coeff (mixed U) i = (-9/22)*Affine.modes U i +
      ((3/22)*coeff (logRate U) i + (3/88)*coeff (doubleRate U) i) := by
  have b := analyticChart U (by simp : ‖(0:ℂ)‖ < 1)
  have c := (pole_analytic (chart_ne t (by simp : ‖(0:ℂ)‖ < 1)).symm).comp b
  have d : AnalyticAt ℂ (logRate U) 0 := c.fun_mul b.deriv
  have a : AnalyticAt ℂ (doubleRate U) 0 := (c.fun_mul c).fun_mul b.deriv
  have y := (analyticAt_const (v:=(3/22:ℂ))).fun_mul d
  have l := (analyticAt_const (v:=(3/88:ℂ))).fun_mul a
  have e : mixed U =ᶠ[𝓝 0] fun w ↦ (-9/22)*deriv (extended U) w +
      ((3/22) * logRate U w + (3/88) * doubleRate U w) := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with w h
    have u := chart_ne t (mem_ball_zero_iff.mp h)
    rw [mixed,Test.rate,lens,multiplier,affine,logRate,doubleRate,doublePole,pole,zero_sub]
    field_simp
    ring
  rw [coeff_congr e,coeff_add (analyticAt_const.fun_mul b.deriv) (y.fun_add l),
    coeff_add y l,Reversion.scale b.deriv,Reversion.scale d,Reversion.scale a]
  rfl

public theorem transformed_sum (t : 2 < p) (u : 0 < k) :
    ∑ U ∈ Collar.block p, transform (multiplier U) (Test.entry lens U) (k-1) =
      (count p:ℂ) * (4/11 * mean (p*k)) - 3/88 * (2:ℂ)⁻¹^(p*k) * mu p := by
  have a : 1 < p := by omega
  have d : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have f : (k:ℂ) ≠ 0 := by exact_mod_cast u.ne'
  have e := log_sum a u
  have z := (eq_div_iff d).mpr ((mul_comm _ _).trans e)
  rw [Finset.sum_congr (s₂:=Collar.block p)
      (g:=fun U ↦ ((-9/22)*Affine.modes U (k-1) +
        ((3/22)*coeff (logRate U) (k-1) + (3/88)*coeff (doubleRate U) (k-1))) /
          ((k-1:ℕ)+1:ℂ)) rfl
      (fun U h ↦ by
        have b : 1 < period U := by rwa [Collar.mem_block.mp h]
        rw [transform_entry b,mixed_coeff b]),← Finset.sum_div,
    Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,modes_sum t,double_sum a u,z,← Nat.cast_succ,Nat.succ_eq_add_one,
    Nat.sub_add_cancel u,mean]
  push_cast
  field_simp
  ring

end Variance

end LogMean

end
end MandelbrotArea.Periods.RadialSum
