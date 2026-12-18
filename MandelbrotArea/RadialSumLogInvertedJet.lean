module

public import MandelbrotArea.RadialSumSplitEnergy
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
# First variation of the scaled critical orbit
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

namespace Post.Inverted

open Gap

public theorem ratio_deriv (M : Motion n) : HasDerivAt (ratioAt M) 1 0 := by
  have t := ((hasDerivAt_id' (0:ℂ)).mul (ratio_analytic M).differentiableAt.hasDerivAt).const_sub 1
  have d := t.fun_inv (by norm_num)
  simp only [Pi.mul_apply,ratio_zero,zero_mul,one_mul,add_zero,sub_zero,neg_neg,one_pow,div_one] at d
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [marks M] with c h
  exact congrArg Inv.inv h.2.1.symm

public lemma pos_deriv (j : ℕ) :
    HasDerivAt (fun c ↦ pos c (j+1)) (pos 0 j ^ 2) 0 := by
  have t := ((hasDerivAt_id' (0:ℂ)).mul
    ((pos_analytic j).differentiableAt.hasDerivAt.fun_pow 2)).const_add 1
  simp only [one_mul,zero_mul,add_zero] at t
  exact t

variable (M : Motion n)

public lemma first_factor : HasDerivAt (fun c ↦ factor c (ratioAt M c) 0) 1 0 := by
  have d := (((ratio_deriv M).add (hasDerivAt_const (0:ℂ) (0:ℂ))).fun_pow 2).fun_div
    ((pos_deriv 0).const_mul 2) (by norm_num [pos])
  norm_num [ratio_zero,pos] at d
  simpa [factor,pos] using d

public lemma next_factor (j : ℕ) :
    HasDerivAt (fun c ↦ factor c (ratioAt M c) (j+1)) (2 * (pos 0 j)^2) 0 := by
  have d := (((ratio_deriv M).add (pos_deriv j)).fun_pow 2).fun_div
    ((pos_deriv (j+1)).const_mul 2) (by norm_num [origin_pos])
  norm_num [ratio_zero,origin_pos] at d
  convert d using 1
  · rfl
  ring

public lemma second_jet :
    HasDerivAt (fun c ↦ jet c (ratioAt M c) 2) (2 * jet 0 1 2) 0 := by
  have a := ((hasDerivAt_const (0:ℂ) (1:ℂ)).mul (first_factor M)).mul (next_factor M 0)
  norm_num [ratio_zero,jet,origin_factor,factor,pos] at a ⊢
  convert a using 1
  funext c
  simp

public theorem later_jet (j : ℕ) :
    HasDerivAt (fun c ↦ jet c (ratioAt M c) (j+2)) ((j+2:ℂ)*jet 0 1 (j+2)) 0 := by
  induction j with
  | zero => simpa only [Nat.cast_zero,zero_add] using second_jet M
  | succ j ih =>
    have d := ih.mul (next_factor M (j+1))
    simp only [origin_pos,one_pow,mul_one,ratio_zero,origin_factor] at d
    convert d using 1
    · rfl
    rw [Nat.cast_add,Nat.cast_one,show j+1+2=j+2+1 by omega,origin_step]
    ring

@[expose] public def extra (j : ℕ) : ℂ := if j = 1 then 1/2 else 0

public theorem jet_deriv (j : ℕ) :
    HasDerivAt (fun c ↦ jet c (ratioAt M c) j) ((j:ℂ)*jet 0 1 j + extra j) 0 := by
  cases j with
  | zero =>
    rw [Nat.cast_zero,zero_mul,extra,ite_eq_right (by decide),add_zero]
    exact hasDerivAt_const (0:ℂ) (1:ℂ)
  | succ j =>
    cases j with
    | zero =>
      have d := first_factor M
      norm_num [jet,extra,factor,pos] at d ⊢
      exact d
    | succ j =>
      simp only [extra,Nat.succ_ne_zero,Nat.succ.injEq,ite_false,add_zero,Nat.cast_succ]
      simpa only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
        using later_jet M j

@[expose] public def excess (j : ℕ) :=
  deriv (fun c ↦ amplitude j c (ratioAt M c)) 0 - (j:ℂ) * amplitude j 0 1

public lemma differentiable (j : ℕ) :
    HasDerivAt (fun c ↦ amplitude j c (ratioAt M c))
      ((j:ℂ)*amplitude j 0 1 + excess M j) 0 := by
  rw [excess,add_sub_cancel]
  exact (amplitude_analytic (ratio_analytic M) j).differentiableAt.hasDerivAt

end Post.Inverted

end LogMean

end
end MandelbrotArea.Periods.RadialSum
