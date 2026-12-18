module

public import MandelbrotArea.RadialSumLogPotentialMovement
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
# A moving source from the second fixed point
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

open Gap

@[expose] public def source (z : ℂ) := z/2 * core z
@[expose] public def potential (z c : ℂ) := shift z 0 (source c)

public lemma source_zero : source 0 = 0 := by simp [source]
public lemma source_analytic : AnalyticAt ℂ source 0 :=
  (analyticAt_id.fun_div analyticAt_const (by norm_num)).fun_mul core_analytic

public lemma potential_analytic (d : z ≠ 0) : AnalyticAt ℂ (potential z) 0 :=
  (shift_analytic d).comp_of_eq source_analytic source_zero

public lemma pole_coeff (d : z ≠ 0) (n : ℕ) : coeff (pole z) n = z⁻¹^(n+1) := by
  have b : AnalyticAt ℂ (fun c : ℂ ↦ (1-c)⁻¹) 0 :=
    (analyticAt_const.fun_sub analyticAt_id).fun_inv (by norm_num)
  have e := Reversion.binomial 0 n
  simp only [pow_one,Nat.zero_add,Nat.choose_self,Nat.cast_one] at e
  have u : pole z = fun c ↦ z⁻¹ * (1-z⁻¹*c)⁻¹ := by
    funext c
    rw [pole,← mul_inv,mul_sub,mul_one,← mul_assoc,mul_inv_cancel₀ d,one_mul]
  rw [u,Reversion.scale (Diagonal.analytic_shift b _),Diagonal.dilate b,e,mul_one,pow_succ']

public lemma shift_deriv (d : z ≠ 0) :
    deriv (shift z 0) =ᶠ[𝓝 0] fun c ↦ -pole z c := by
  have q := sub_ne_zero.mpr d
  have a : ContinuousAt (fun c : ℂ ↦ (z-c)/(z-0)) 0 := by fun_prop (disch:=assumption)
  have e := a.eventually
    (Complex.isOpen_slitPlane.eventually_mem (slit q))
  filter_upwards [e] with c h
  have t := ((((hasDerivAt_id' c).const_sub z).div_const (z-0)).clog h).deriv
  unfold shift
  rw [t,pole,div_div_div_cancel_right₀ q]
  ring

variable (M : Motion (n+1))

@[expose] public def multiplier (c : ℂ) := 2*M.move 1 c

public lemma multiplier_analytic : AnalyticAt ℂ (multiplier M) 0 :=
  analyticAt_const.fun_mul (M.analytic _ (one_phase _ M.pos))

public lemma multiplier_ne : multiplier M 0 ≠ 0 := by
  rw [multiplier,M.initial _ (one_phase _ M.pos),inv_one]; norm_num

public lemma reciprocal_eq :
    M.reciprocal 1 =ᶠ[𝓝 0] fun c ↦ (multiplier M c)⁻¹^(n+1) := by
  filter_upwards [M.one] with c h
  exact fixed_weight h (n+1)

public theorem reverted :
    (fun c ↦ source (c*multiplier M c)) =ᶠ[𝓝 0] fun c ↦ c := by
  have a : AnalyticAt ℂ (mark M) 0 := analyticAt_id.fun_mul (ratio_analytic M)
  have t := a.continuousAt.tendsto
  rw [show mark M 0 = 0 by rw [mark,zero_mul]] at t
  filter_upwards [t.eventually reversed.left,marks M,
    (multiplier_analytic M).continuousAt.eventually_ne (multiplier_ne M)] with c h b v
  obtain ⟨j,e,_,_⟩ := b
  have y : c*multiplier M c = mark M c*cubic (mark M c) := by
    rw [multiplier,← e,cubic]
    linear_combination 2*(1-mark M c)*j
  have q : 1-mark M c ≠ 0 := by rw [e]; exact right_ne_zero_of_mul v
  rw [source,core,y,h,← y,multiplier,← e]
  field_simp

public theorem analytic_part (d : z ≠ 0) :
    (n+1:ℂ) * coeff (potential z) (n+1) =
      coeff (fun c ↦ -pole z c * M.reciprocal 1 c) n := by
  have a : (fun c ↦ potential z (c*multiplier M c)) =ᶠ[𝓝 0] shift z 0 := by
    filter_upwards [reverted M] with c h
    rw [potential,h]
  rw [Reversion.invert (multiplier_analytic M) (multiplier_ne M) (potential_analytic d) a]
  apply coeff_congr
  filter_upwards [shift_deriv d,reciprocal_eq M] with c u v
  rw [u,v]

end Post.Potential

end LogMean

end
end MandelbrotArea.Periods.RadialSum
