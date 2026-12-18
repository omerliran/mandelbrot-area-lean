module

public import MandelbrotArea.RadialSumLogGapCoefficient
public import MandelbrotArea.Binomial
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
# Binomial evaluation of the contribution from the repelling fixed point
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

namespace Gap

open Polynomial

namespace Motion

variable (M : Motion n)

public lemma fixed_parameter :
    (fun z ↦ M.move 1 (z*(1-z))) =ᶠ[𝓝 0] fun z ↦ 1-z := by
  have d : Tendsto (fun z : ℂ ↦ z*(1-z)) (𝓝 0) (𝓝 0) := by
    have e : ContinuousAt (fun z : ℂ ↦ z*(1-z)) 0 := by fun_prop
    simpa using e.tendsto
  have a := (M.analytic 1 (one_phase _ M.pos)).continuousAt.tendsto.comp d
  rw [M.initial _ (one_phase _ M.pos),inv_one] at a
  have b := (a.sub (show Tendsto (fun z : ℂ ↦ z) (𝓝 0) (𝓝 0) from tendsto_id)).eventually_ne
    (show (1:ℂ)-0 ≠ 0 by norm_num)
  filter_upwards [d.eventually M.one,b] with z h e
  have k : (M.move 1 (z*(1-z)))^2 + z*(1-z) = M.move 1 (z*(1-z)) :=
    (fixed_iff one_pos).mp h
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (show (M.move 1 (z*(1-z)) - z) * (M.move 1 (z*(1-z)) - (1-z)) = 0 by
      linear_combination k)).resolve_left e)

public lemma fixed_multiplier :
    (fun z ↦ M.reciprocal 1 (z*(1-z))) =ᶠ[𝓝 0] fun z ↦ (2:ℂ)⁻¹^n * (1-z)⁻¹^n := by
  filter_upwards [M.fixed_parameter] with z h
  have a : point (z*(1-z)) (M.move 1 (z*(1-z))) 1 = M.move 1 (z*(1-z)) := by
    rw [h]
    change (1-z)^2 + z*(1-z) = 1-z
    ring
  have b := weight_pow a n
  rw [one_mul,mulAt_step] at b
  rw [reciprocal,b]
  change ((2 * M.move 1 (z*(1-z)) * 1)^n)⁻¹ = _
  rw [h,mul_one,mul_pow,mul_inv,inv_pow,inv_pow]

public lemma fixed_coeff (j : ℕ) :
    (j+1:ℂ) * coeff (M.reciprocal 1) (j+1) =
      (2:ℂ)⁻¹^n * n * ((n+2*j+1).choose j:ℂ) := by
  have a : AnalyticAt ℂ (fun z : ℂ ↦ 1-z) 0 := analyticAt_const.fun_sub analyticAt_id
  have d : (1:ℂ)-0 ≠ 0 := by norm_num
  have e := Reversion.invert a d (M.reciprocal_analytic _ (one_phase _ M.pos))
    M.fixed_multiplier j
  rw [e,← show ((n+j+1+j).choose j:ℂ) = ((n+2*j+1).choose j:ℂ) by
    rw [show n+j+1+j=n+2*j+1 by omega],← Reversion.binomial,
    ← Reversion.scale ((a.fun_inv d).fun_pow (n+j+1+1))]
  apply coeff_congr
  filter_upwards [a.continuousAt.eventually_ne d] with z h
  rw [((((hasDerivAt_id' z).const_sub 1).fun_inv h).fun_pow n |>.const_mul
    ((2:ℂ)⁻¹^n)).deriv]
  obtain ⟨m,r⟩ := Nat.exists_eq_succ_of_ne_zero M.pos.ne'
  simp only [r,Nat.succ_eq_add_one,Nat.add_sub_cancel,pow_add,pow_one]
  field_simp

end Motion

public theorem explicit_trace (t : j+1 < n+1) :
    (j+1:ℂ) * coeff (combined n) (j+1) =
      -(2:ℂ)⁻¹^(n+1) * (n+1) * ((n+1+2*j+1).choose j:ℂ) := by
  obtain ⟨M⟩ := has_motion (Nat.succ_pos n)
  rw [M.positive_coeff (Nat.succ_pos j) t,mul_neg,M.fixed_coeff]
  simp only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one]
  ring

end Gap

end LogMean

end
end MandelbrotArea.Periods.RadialSum
