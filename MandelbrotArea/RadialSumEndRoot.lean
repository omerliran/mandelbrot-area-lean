module

public import MandelbrotArea.RadialSumHyperLimit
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
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# The two square-root branches at the cardioid cusp
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Endpoint

open Susceptibility Rotation
open Real (circleAverage)
open Complex (I)
variable {u v : ℂ} {r s : ℕ}

@[expose] public def root (z : ℂ) := Complex.sqrt (1-z)
@[expose] public def W (z : ℂ) := 1-root z
@[expose] public def J (z : ℂ) := 1+root z

public lemma square (z : ℂ) : root z ^ 2 = 1-z := by
  rw [root,Complex.sqrt,Complex.cpow_ofNat_inv_pow]

public lemma root_re (z : ℂ) : 0 ≤ (root z).re := by
  rw [root,Complex.sqrt,Complex.cpow_inv_two_re]
  positivity

public lemma root_ne (h : z ≠ 1) : root z ≠ 0 := by
  intro e
  have y := square z
  rw [e,zero_pow (by decide)] at y
  exact h (sub_eq_zero.mp y.symm).symm

public lemma branch (z : ℂ) : W z * J z = z := by
  rw [W,J]
  linear_combination -(square z)

public lemma W_ne (h : z ≠ 0) : W z ≠ 0 := left_ne_zero_of_mul (by rw [branch];exact h : W z*J z≠0)
public lemma J_ne (h : z ≠ 0) : J z ≠ 0 := right_ne_zero_of_mul (by rw [branch];exact h : W z*J z≠0)

public lemma root_zero : root 0 = 1 := by rw [root,sub_zero,Complex.sqrt_one]
public lemma W_zero : W 0 = 0 := by rw [W,root_zero,sub_self]
public lemma J_zero : J 0 = 2 := by rw [J,root_zero,one_add_one_eq_two]

public lemma root_cont (h : ‖z‖ ≤ 1) : ContinuousAt root z := by
  have l : 0 ≤ (1-z).re := by rw [Complex.sub_re,Complex.one_re];exact sub_nonneg.mpr ((Complex.re_le_norm _).trans h)
  exact (Complex.continuousAt_sqrt (Or.inl l)).comp (continuousAt_const.sub continuousAt_id)

public lemma regular (h : ‖z‖ ≤ 1) (e : z ≠ 1) : 1-z ∈ Complex.slitPlane := by
  have l : 0 ≤ (1-z).re := by rw [Complex.sub_re,Complex.one_re];exact sub_nonneg.mpr ((Complex.re_le_norm _).trans h)
  rcases l.eq_or_lt with y|y
  · right
    exact fun i ↦ e (sub_eq_zero.mp (Complex.ext y.symm i : 1-z=0)).symm
  exact Or.inl y

public lemma analytic (h : ‖z‖ < 1) : AnalyticAt ℂ root z := by
  have e : z ≠ 1 := by intro b;rw [b,norm_one] at h; exact h.false
  have y := Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane _ (regular h.le e)
  exact y.comp (analyticAt_const.fun_sub analyticAt_id)

public lemma W_analytic (h : ‖z‖ < 1) : AnalyticAt ℂ W z :=
  analyticAt_const.fun_sub (analytic h)

public lemma J_analytic (h : ‖z‖ < 1) : AnalyticAt ℂ J z :=
  analyticAt_const.fun_add (analytic h)

public lemma root_deriv (h : ‖z‖ ≤ 1) (e : z ≠ 1) :
    HasDerivAt root (-(2*root z)⁻¹) z := by
  refine ((Complex.hasDerivAt_sqrt (regular h e)).comp z
    ((hasDerivAt_id' z).const_sub 1)).congr_deriv ?_
  rw [root,Complex.sqrt,show (-1/2:ℂ)=-(2:ℂ)⁻¹ by ring,Complex.cpow_neg]
  ring

public lemma W_deriv (h : ‖z‖ ≤ 1) (e : z ≠ 1) :
    HasDerivAt W ((2*root z)⁻¹) z := by
  have y := (root_deriv h e).const_sub (1:ℂ)
  rw [neg_neg] at y
  exact y

public lemma inverse :
    (fun z ↦ W (z*(2-z))) =ᶠ[𝓝 0] fun z ↦ z := by
  have h : Tendsto (fun z : ℂ ↦ z*(2-z)) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun z : ℂ ↦ z*(2-z)) 0 by fun_prop).tendsto
  have y := (root_cont (by simp : ‖(0:ℂ)‖ ≤ 1)).tendsto.comp h
  rw [root_zero] at y
  filter_upwards [(y.add (tendsto_id.const_sub 1)).eventually_ne
    (by norm_num : (1:ℂ)+(1-0) ≠ 0)] with z e
  have b : root (z*(2-z)) + (1-z) ≠ 0 := e
  rw [W]
  have a := (mul_eq_zero.mp
    (show (root (z*(2-z)) - (1-z)) * (root (z*(2-z)) + (1-z)) = 0 by
      linear_combination square (z*(2-z)))).resolve_right b
  linear_combination -a

end TracePair.Endpoint

end
end MandelbrotArea.Periods.RadialSum
