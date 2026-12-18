module

public import MandelbrotArea.RadialSumLogPostDisk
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
# Continuation of the deformed centers in their own charts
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

namespace Post

@[expose] public def moved (U : ↑components) (z : ℂ) := extended U 0 + change 1 U z

@[expose] public def angle (U : ↑components) (z : ℂ) := (z / moved U z)^period U

public lemma moved_analytic (U : ↑components) : AnalyticOnNhd ℂ (moved U) zone :=
  fun _ h ↦ analyticAt_const.fun_add (change_analytic (le_refl 1) U _ h)

public lemma origin_ne (h : 1 < period U) : extended U 0 ≠ 0 :=
  chart_ne h (by simp : ‖(0:ℂ)‖ < 1)

public lemma origin_size (h : 1 < period U) : 1/4 ≤ ‖extended U 0‖ := by
  have a := cardioid_constraint (not_cardioid h (by simp : ‖(0:ℂ)‖ < 1))
  rw [norm_mul,Complex.norm_ofNat] at a
  nlinarith [norm_nonneg (1-4*extended U 0),norm_nonneg (extended U 0)]

public lemma away (d : 1 < period U) (h : z ∈ zone) : 1/6 ≤ ‖moved U z‖ := by
  have t := norm_sub_le (moved U z) (change 1 U z)
  rw [show moved U z - change 1 U z = extended U 0 by rw [moved,add_sub_cancel_right]] at t
  linarith [origin_size d,displacement_bound h U]

public lemma moved_ne (d : 1 < period U) (h : z ∈ zone) : moved U z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (away d h))

public lemma angle_analytic (d : 1 < period U) : AnalyticOnNhd ℂ (angle U) zone :=
  fun _ h ↦ (analyticAt_id.fun_div (moved_analytic U _ h) (moved_ne d h)).fun_pow _

public lemma angle_bound (d : 1 < period U) (h : z ∈ zone) : ‖angle U z‖ < 1 := by
  rw [angle,norm_pow]
  apply pow_lt_one₀ (norm_nonneg _) _ (period_pos U).ne'
  rw [norm_div,div_lt_one (norm_pos_iff.mpr (moved_ne d h))]
  linarith [away d h,small_norm h]

public lemma local_moved (d : 1 < period U) : moved U =ᶠ[𝓝 0] fun z ↦ deformed U (z^period U) := by
  filter_upwards [change_local 1 d] with z h
  rw [moved,h,model,model,deformed_zero d]
  simp [primitive]

public lemma small_power (U : ↑components) :
    Tendsto (fun z : ℂ ↦ z ^ period U) (𝓝 0) (𝓝 0) := by
  have a := (tendsto_id : Tendsto id (𝓝 (0:ℂ)) (𝓝 0)).pow (period U)
  simpa [zero_pow (period_pos U).ne'] using a

public theorem charts (d : 1 < period U) (h : z ∈ zone) :
    moved U z = extended U (angle U z) := by
  have g : AnalyticOnNhd ℂ (fun z ↦ extended U (angle U z)) zone :=
    fun z b ↦ (analyticChart U (angle_bound d b)).comp (angle_analytic d z b)
  apply (moved_analytic U).eqOn_of_preconnected_of_eventuallyEq g connected inside_zero _ h
  filter_upwards [local_moved d,(small_power U).eventually (law d),
    zone_open.eventually_mem inside_zero] with v a b r
  have e := moved_ne d r
  have k : angle U v = branch U (v ^ period U) := by
    rw [angle,div_pow,div_eq_iff (pow_ne_zero _ e),a]
    exact b.symm
  rw [a,k,deformed]

public theorem on_component (d : 1 < period U) (h : z ∈ zone) : moved U z ∈ U.val :=
  (charts d h).symm ▸ Spectrum.inside U (angle_bound d h)

public theorem chart_log (d : 1 < period U) (h : z ∈ zone) :
    Complex.exp (change 0 U z) = moved U z / extended U 0 := by
  have a : AnalyticOnNhd ℂ (fun z ↦ Complex.exp (change 0 U z)) zone :=
    fun _ b ↦ (change_analytic zero_le_one U _ b).cexp
  have b : AnalyticOnNhd ℂ (fun z ↦ moved U z / extended U 0) zone :=
    fun _ e ↦ (moved_analytic U _ e).fun_div analyticAt_const (origin_ne d)
  apply a.eqOn_of_preconnected_of_eventuallyEq b connected inside_zero _ h
  filter_upwards [change_local 0 d,local_moved d,zone_open.eventually_mem inside_zero] with v e f g
  rw [e,model,model,deformed_zero d,← f]
  simp [primitive,div_self (origin_ne d),Complex.exp_log (div_ne_zero (moved_ne d g) (origin_ne d))]

end Post

end LogMean

end
end MandelbrotArea.Periods.RadialSum
