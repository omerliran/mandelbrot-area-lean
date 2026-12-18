module

public import MandelbrotArea.RadialSumLogPostCubic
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
# Algebraic displacement and a logarithmic derivative of the aggregate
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

@[expose] public def displaced (z : ℂ) := z * (1/2 * (core z + (-1)))

public theorem displaced_analytic : AnalyticAt ℂ displaced 0 :=
  analyticAt_id.fun_mul (analyticAt_const.fun_mul (core_analytic.fun_add analyticAt_const))

public theorem displaced_equation :
    ∀ᶠ z in 𝓝 (0:ℂ), (displaced z + z/2)^3 - z/2 * displaced z = 0 := by
  filter_upwards [cubic_equation] with z h
  rw [displaced]
  linear_combination -(z^2/4)*h

public lemma core_one (z : ℂ) : corePower 1 z = core z := by simp [corePower,primitive]

public lemma core_displacement (n : ℕ) :
    coeff displaced (n+1) = 1/2 * coeff (fun z ↦ core z + (-1)) n := by
  have a := core_analytic.fun_add (analyticAt_const (v:=(-1:ℂ)))
  unfold displaced
  rw [Reversion.shift (analyticAt_const.fun_mul a),Reversion.scale a]

public lemma displacement_high (j : ℕ) :
    coeff displaced (1+j+1) = total 1 (1+j+1) := by
  have e := core_power_coeff 1 j
  simp only [show corePower 1 = core from funext core_one] at e
  rw [positive one_pos,core_displacement,Nat.add_comm 1 j,coeff_add core_analytic analyticAt_const,
    Gap.const_coeff,add_zero,eq_div_iff (by exact_mod_cast Nat.succ_ne_zero j : (j+1:ℂ) ≠ 0),
    show j+1+1+2*j+1=1+2*(j+1)+j by omega, pow_succ _ (j+1)]
  linear_combination e/2

public theorem displacement_coeff (n : ℕ) : total 1 n = coeff displaced n := by
  cases n with
  | zero => rw [zero,Reversion.zero,displaced,zero_mul]
  | succ n =>
    cases n with
    | zero =>
      rw [low,core_displacement,Reversion.zero,core_zero]
      ring
    | succ n =>
      rw [show n+1=1+n by omega]
      exact (displacement_high n).symm

@[expose] public def logLine (a z : ℂ) := Complex.log (1-a*z)

public lemma line_analytic (a : ℂ) : AnalyticAt ℂ (logLine a) 0 :=
  (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)).clog (by simp)

public lemma line_deriv (a : ℂ) :
    deriv (logLine a) =ᶠ[𝓝 0] fun z ↦ -a*(1-a*z)⁻¹ := by
  have h : ContinuousAt (fun z : ℂ ↦ 1-a*z) 0 := by fun_prop
  filter_upwards [h.eventually (Complex.isOpen_slitPlane.eventually_mem (by simp))] with z u
  have e := ((((hasDerivAt_id' z).const_mul a).const_sub 1).clog u).deriv
  unfold logLine
  rw [e,mul_one,div_eq_mul_inv]

public lemma line_coeff (a : ℂ) (n : ℕ) :
    (n+1:ℂ)*coeff (logLine a) (n+1) = -a^(n+1) := by
  have b : AnalyticAt ℂ (fun z : ℂ ↦ (1-z)⁻¹) 0 :=
    (analyticAt_const.fun_sub analyticAt_id).fun_inv (by norm_num)
  have e := Reversion.binomial 0 n
  simp only [pow_one,Nat.zero_add,Nat.choose_self,Nat.cast_one] at e
  rw [← Reversion.diff,coeff_congr (line_deriv a),Reversion.scale (Diagonal.analytic_shift b a),
    Diagonal.dilate b,e,pow_succ]
  ring

@[expose] public def logChange (z : ℂ) :=
  corePower 0 z + logLine 2 z + (-1)*logLine (3/2) z

public theorem log_analytic : AnalyticAt ℂ logChange 0 :=
  ((core_power_analytic 0).fun_add (line_analytic 2)).fun_add
    (analyticAt_const.fun_mul (line_analytic _))

public lemma zero_log : logChange 0 = 0 := by
  simp [logChange,corePower,primitive,core_zero,logLine]

public theorem logarithm_coeff (n : ℕ) : total 0 n = coeff logChange n := by
  cases n with
  | zero => rw [zero,Reversion.zero,zero_log]
  | succ n =>
    have t := core_power_coeff 0 n
    have a : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply mul_left_cancel₀ a
    unfold logChange
    rw [logarithmic,coeff_add ((core_power_analytic 0).fun_add (line_analytic 2))
        (analyticAt_const.fun_mul (line_analytic (3/2))),
      coeff_add (core_power_analytic 0) (line_analytic 2),Reversion.scale (line_analytic _),
      mul_add,mul_add,line_coeff,t,mul_left_comm _ (-1:ℂ),line_coeff,
      show 0+2*(n+1)+n=n+1+2*n+1 by omega]
    ring

public theorem model_tail (a : 0 < m) (j : ℕ) :
    total m (m+j+1) = coeff (fun z ↦ (z/2)^m * corePower m z) (m+j+1) := by
  have t := core_power_coeff m j
  have d : (j+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have e : (fun z ↦ (z/2)^m * corePower m z) =
      (fun z ↦ (2:ℂ)⁻¹^m * (z^m * corePower m z)) := by
    funext z
    rw [div_eq_mul_inv,mul_pow,mul_comm (z^m),mul_assoc]
  have h : AnalyticAt ℂ (fun z ↦ z^m*corePower m z) 0 :=
    (analyticAt_id.fun_pow m).fun_mul (core_power_analytic m)
  rw [positive a,e,Reversion.scale h,show m+j+1=j+1+m by omega,
    Tip.shifted_coeff (core_power_analytic m) m (j+1),div_eq_iff d,
    show j+1+m+2*j+1=m+2*(j+1)+j by omega,pow_add]
  linear_combination -(2:ℂ)⁻¹^m * t

end Post

end LogMean

end
end MandelbrotArea.Periods.RadialSum
