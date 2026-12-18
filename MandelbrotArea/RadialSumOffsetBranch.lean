module

public import MandelbrotArea.RadialSumOffsetPolynomial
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
# The Catalan parameter on its full convergence disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Offset

open Susceptibility
open LogMean.Post.Laurent (First Double)
open LogMean.Post
open Project (channel allPairs)

@[expose] public def disc := ball (0:ℂ) (1/4)
@[expose] public def arg (u : ℂ) := u*(1-u)
@[expose] public def domain := {u : ℂ | arg u ∈ disc ∧ u.re < 1/2 ∧ u ≠ 0}

public lemma at_zero : (0:ℂ) ∈ disc := mem_ball_self (by norm_num)

public lemma arg_zero : arg 0 = 0 := by simp [arg]

public lemma domain_open : IsOpen domain :=
  (isOpen_ball.preimage (show Continuous arg by unfold arg; fun_prop)).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter (isOpen_ne_fun continuous_id continuous_const))

public lemma inside (x : ℝ) (u : 0 < x) (v : x < 1/2) : (x:ℂ) ∈ domain := by
  refine ⟨?_,v,by exact_mod_cast u.ne'⟩
  rw [disc,mem_ball_zero_iff,arg,← Complex.ofReal_one,← Complex.ofReal_sub,
    ← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (show 0 < x*(1-x) from mul_pos u (by linarith))]
  nlinarith [sq_pos_of_ne_zero (show x-1/2 ≠ 0 by linarith)]

public lemma first_ne (h : z.re < 1/2) : 1-z ≠ 0 := by
  rintro t
  rw [← sub_eq_zero.mp t,Complex.one_re] at h
  norm_num at h

public lemma second_ne (h : z.re < 1/2) : 1-2*z ≠ 0 := by
  intro t
  have e := congrArg Complex.re t
  norm_num [Complex.mul_re] at e
  linarith

public lemma arg_ne (h : z ∈ domain) : arg z ≠ 0 := mul_ne_zero h.2.2 (first_ne h.2.1)

public lemma slit (h : z ∈ disc) : 1-4*z ∈ Complex.slitPlane := by
  rw [disc,mem_ball_zero_iff] at h
  apply Complex.mem_slitPlane_iff.mpr
  left
  norm_num [Complex.mul_re]
  linarith [Complex.re_le_norm z]

@[expose] public def root (z : ℂ) := Complex.sqrt (1-4*z)
@[expose] public def branch (z : ℂ) := (1-root z)/2

public lemma analytic_root : AnalyticOnNhd ℂ root disc := by
  intro z h
  have t : AnalyticAt ℂ (fun x : ℂ ↦ 1-4*x) z :=
    analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)
  exact (Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane _ (slit h)).comp_of_eq t rfl

public lemma analytic_branch : AnalyticOnNhd ℂ branch disc := fun _ h ↦
  (analyticAt_const.fun_sub (analytic_root _ h)).fun_div analyticAt_const two_ne_zero

public lemma root_sq (h : z ∈ disc) : root z ^ 2 = 1-4*z := by
  have v := Complex.slitPlane_ne_zero (slit h)
  rw [root,sqrt_eq_exp v,sq,← Complex.exp_add,add_halves,Complex.exp_log v]

public lemma root_ne (h : z ∈ disc) : root z ≠ 0 := by
  intro e
  have t := root_sq h
  rw [e,zero_pow (by decide)] at t
  exact Complex.slitPlane_ne_zero (slit h) t.symm

public lemma root_nonneg (z : ℂ) : 0 ≤ (root z).re := by
  rw [root,Complex.sqrt,Complex.cpow_inv_two_re]
  exact Real.sqrt_nonneg _

public lemma branch_zero : branch 0 = 0 := by simp [branch,root]

public lemma inverse (h : z ∈ disc) : arg (branch z) = z := by
  rw [arg,branch]
  linear_combination -(root_sq h)/4

public lemma undo (h : arg z ∈ disc) (u : z.re < 1/2) : branch (arg z) = z := by
  have e : (branch (arg z)-z) * (1-branch (arg z)-z) = 0 := by
    have d := inverse h
    unfold arg at d ⊢
    linear_combination d
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp e).resolve_right
  intro d
  have t := congrArg Complex.re d
  simp only [branch,Complex.sub_re,Complex.one_re,Complex.div_ofNat_re,Complex.zero_re] at t
  linarith [root_nonneg (arg z)]

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
