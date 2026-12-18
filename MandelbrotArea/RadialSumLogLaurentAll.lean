module

public import MandelbrotArea.RadialSumLogLaurentFormula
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
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Rational evaluation of the sums of all fixed negative powers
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

public lemma local_identity (m : ℕ) :
    ∀ᶠ z in 𝓝 (0:ℂ),
      z^(m+1) * ((m+1:ℂ)*Inverted.whole m z + dual (m+1) z) =
        (m+1:ℂ)*(2:ℂ)^(m+1) * (main m z - polynomial m z) := by
  filter_upwards [zone_open.eventually_mem inside_zero,local_expansion (main_analytic m),
    local_expansion (dual_analytic (m+1) _ inside_zero)] with z b t d
  exact sum_identity m z b t d

public theorem crossed (m : ℕ) (a : ‖w‖ < 1/40) :
    (parameter w)^(m+1) * ((m+1:ℂ)*Inverted.whole m (parameter w) + dual (m+1) (parameter w)) =
      (m+1:ℂ)*(2:ℂ)^(m+1) * (branch m w - polynomial m (parameter w)) := by
  let D := ball (0:ℂ) (1/40)
  have t : AnalyticOnNhd ℂ (fun z ↦ z^(m+1) * ((m+1:ℂ)*Inverted.whole m z + dual (m+1) z)) zone :=
    fun _ h ↦ (analyticAt_id.fun_pow _).fun_mul
      ((analyticAt_const.fun_mul (Inverted.analytic _ _ h)).fun_add (dual_analytic _ _ h))
  have f : AnalyticOnNhd ℂ (fun v ↦ (parameter v)^(m+1) *
      ((m+1:ℂ)*Inverted.whole m (parameter v) + dual (m+1) (parameter v))) D :=
    fun _ h ↦ (t _ (mapped (mem_ball_zero_iff.mp h))).comp (param_analytic _)
  have d : AnalyticOnNhd ℂ (fun v ↦ (m+1:ℂ)*(2:ℂ)^(m+1) *
      (branch m v - polynomial m (parameter v))) D :=
    fun _ _ ↦ analyticAt_const.fun_mul
      (((((analyticAt_const.fun_sub analyticAt_id).fun_pow _).fun_neg).fun_div
        analyticAt_const (Inverted.number m)).fun_sub ((polynomial_analytic _ _).comp (param_analytic _)))
  apply f.eqOn_of_preconnected_of_eventuallyEq d (convex_ball _ _).isPreconnected
    (mem_ball_self (by norm_num)) _ (mem_ball_zero_iff.mpr a)
  have l := (param_analytic 0).continuousAt.tendsto
  rw [param_zero] at l
  filter_upwards [l.eventually (local_identity m),branch_local m] with v b e
  rw [b]
  exact congrArg (fun x ↦ (m+1:ℂ)*(2:ℂ)^(m+1)*(x-polynomial m (parameter v))) e

@[expose] public def expression (m : ℕ) (w : ℂ) :=
  ((2:ℂ)/parameter w)^(m+1) *
    (-(1-w)^(m+1) - (m+1:ℂ)*polynomial m (parameter w)) - dual (m+1) (parameter w)

public lemma expression_eq (m : ℕ) (a : ‖w‖ < 1/40) :
    expression m w = (m+1:ℂ)*Inverted.whole m (parameter w) := by
  unfold expression
  by_cases t : parameter w = 0
  · have e : Inverted.whole m 0 = 0 := by
      have u := (Inverted.by_degree m inside_zero).tsum_eq.symm
      rw [u,tsum_eq_single 0]
      · simp [Inverted.total]
      intro n h
      rw [zero_pow h,mul_zero]
    rw [t,dual_zero,e,div_zero,zero_pow (Nat.succ_ne_zero _),zero_mul,sub_zero,mul_zero]
  have r := crossed m a
  rw [branch] at r
  have d := Inverted.number m
  rw [div_pow,div_mul_eq_mul_div,sub_eq_iff_eq_add,div_eq_iff (pow_ne_zero _ t)]
  field_simp at r
  linear_combination -r

public theorem all_negative_powers (m : ℕ) (a : ‖w‖ < 1/40) :
    HasSum (fun U : ↑components ↦ ((central U).val⁻¹)^(m+1) -
      ((moved U (parameter w))⁻¹)^(m+1)) (expression m w) := by
  rw [expression_eq m a]
  refine ((Inverted.absolute m (mapped a)).mul_left (m+1:ℂ)).congr_fun fun U ↦ ?_
  rw [Inverted.move,Inverted.primitive,Inverted.primitive]
  have d := Inverted.number m
  field_simp
  ring

end Post.Laurent

end LogMean

end
end MandelbrotArea.Periods.RadialSum
