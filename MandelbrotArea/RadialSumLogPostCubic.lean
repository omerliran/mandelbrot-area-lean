module

public import MandelbrotArea.RadialSumLogPostDiagonal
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
# The algebraic function that adds the deformed centers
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

@[expose] public def cubic (w : ℂ) := 2*(1-w)^2
@[expose] public def core (z : ℂ) := (1-inverse cubic z)⁻¹
@[expose] public def corePower (m : ℕ) (z : ℂ) := primitive m 1 (core z)

public lemma cubic_analytic : AnalyticAt ℂ cubic 0 :=
  analyticAt_const.fun_mul ((analyticAt_const.fun_sub analyticAt_id).fun_pow _)

public lemma cubic_ne : cubic 0 ≠ 0 := by norm_num [cubic]

public lemma reversed : Inverse cubic (inverse cubic) := inverse_spec cubic_analytic cubic_ne

public lemma core_zero : core 0 = 1 := by rw [core,reversed.zero,sub_zero,inv_one]

public lemma core_analytic : AnalyticAt ℂ core 0 :=
  (analyticAt_const.fun_sub reversed.analytic).fun_inv (by rw [reversed.zero]; norm_num)

public theorem cubic_equation : ∀ᶠ z in 𝓝 (0:ℂ), core z = 1 + z/2 * core z ^ 3 := by
  have e := reversed.analytic.continuousAt.eventually_ne
    (show inverse cubic 0 ≠ 1 by rw [reversed.zero]; norm_num)
  filter_upwards [reversed.right,e] with z d h
  rw [cubic] at d
  rw [core]
  have a := sub_ne_zero.mpr (Ne.symm h)
  nth_rw 2 [← show inverse cubic z * (2*(1-inverse cubic z)^2) = z from d]
  field_simp
  ring

public lemma core_power_analytic (m : ℕ) : AnalyticAt ℂ (corePower m) 0 :=
  (primitive_analytic m one_ne_zero).comp_of_eq core_analytic core_zero

@[expose] public def source (m : ℕ) (z : ℂ) := primitive m 1 (1-z)⁻¹

public lemma source_deriv (m : ℕ) :
    deriv (source m) =ᶠ[𝓝 0] fun z ↦ (1-z)⁻¹^(m+1) := by
  let f : ℂ → ℂ := fun z ↦ (1-z)⁻¹
  have b : AnalyticAt ℂ f 0 := (analyticAt_const.fun_sub analyticAt_id).fun_inv (by norm_num)
  have c : f 0 / 1 ∈ Complex.slitPlane := by
    simp [f]
  have e := (b.fun_div analyticAt_const one_ne_zero).continuousAt.eventually
    (Complex.isOpen_slitPlane.eventually_mem c)
  filter_upwards [e,eventually_ne_nhds (by norm_num : (0:ℂ) ≠ 1)] with z h a
  have u := sub_ne_zero.mpr (Ne.symm a)
  have d := (((hasDerivAt_id' z).const_sub 1).fun_inv u)
  have v := power_deriv d (inv_ne_zero u) one_ne_zero h m
  unfold source
  rw [v.deriv,pow_succ _ m,div_inv_eq_mul,neg_neg]
  field_simp

public theorem core_power_coeff (m j : ℕ) :
    (j+1:ℂ)*coeff (corePower m) (j+1) =
      (2:ℂ)⁻¹^(j+1) * ((m+2*(j+1)+j).choose j:ℂ) := by
  have l : (fun z ↦ corePower m (z*cubic z)) =ᶠ[𝓝 0] source m := by
    filter_upwards [reversed.left] with z h
    rw [corePower,core,h,source]
  rw [Reversion.invert cubic_analytic cubic_ne (core_power_analytic m) l,
    ← Reversion.binomial]
  have a : AnalyticAt ℂ (fun z : ℂ ↦ (1-z)⁻¹^(m+2*(j+1)+1)) 0 :=
    ((analyticAt_const.fun_sub analyticAt_id).fun_inv (by norm_num)).fun_pow _
  rw [← Reversion.scale a]
  apply coeff_congr
  filter_upwards [source_deriv m] with z h
  rw [h,cubic,mul_inv,mul_pow,← inv_pow,← pow_mul,
    ← mul_assoc,mul_comm ((1-z)⁻¹^(m+1)),mul_assoc,← pow_add]
  rw [show m+1+2*(j+1)=m+2*(j+1)+1 by omega]

end Post

end LogMean

end
end MandelbrotArea.Periods.RadialSum
