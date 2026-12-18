module

public import MandelbrotArea.RadialSumChebyshevLog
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
# Product of normalized orbit factors over one exact period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Chebyshev

open Susceptibility
open Lauricella (K)

@[expose] public def factor (c : ℂ) (U : ↑components) (w : ℂ) := c - extended U w

@[expose] public def whole (p : ℕ) (c : ℂ) := ∏ U ∈ Collar.block p, factor c U

public lemma whole_ne (h : Repelling c) (p : ℕ) (l : ‖w‖ ≤ 1) : whole p c w ≠ 0 := by
  rw [whole,Finset.prod_apply]
  exact Finset.prod_ne_zero_iff.mpr (fun U _ ↦ sub_ne_zero.mpr (separate h U l))

public theorem whole_deriv (h : Repelling c) (p : ℕ) (l : ‖w‖ ≤ 1) :
    HasDerivAt (whole p c) (-Exterior.block p c w * whole p c w) w := by
  have i (U : ↑components) (_ : U ∈ Collar.block p) :
      HasDerivAt (factor c U) (-deriv (extended U) w) w :=
    (at_circle U l).differentiableAt.hasDerivAt.const_sub c
  have d (U : ↑components) (e : U ∈ Collar.block p) := (i U e).differentiableAt
  have a (U : ↑components) (_ : U ∈ Collar.block p) : factor c U w ≠ 0 :=
    sub_ne_zero.mpr (separate h U l)
  refine (DifferentiableAt.finsetProd d).hasDerivAt.congr_deriv ?_
  rw [← div_eq_iff (whole_ne h p l),whole,← logDeriv_apply,logDeriv_prod a d,Exterior.block,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun U e ↦ ?_
  rw [logDeriv_apply,(i U e).deriv,Exterior.entry,neg_div,div_eq_mul_inv,mul_comm]
  rfl

public theorem whole_ratio (h : Repelling c) (p : ℕ) (l : ‖w‖ ≤ 1) :
    whole p c w / whole p c 0 = Complex.exp (primitive p c w) := by
  by_cases t : 0 < p
  · let F := fun z ↦ whole p c z * Complex.exp (-primitive p c z)
    have y (z : ℂ) (e : ‖z‖ ≤ 1) : HasDerivAt F 0 z := by
      refine ((whole_deriv h p e).fun_mul (primitive_deriv h t e).neg.cexp).congr_deriv ?_
      dsimp only [Pi.neg_apply]
      ring
    have d (z : ℂ) (e : z ∈ ball (0:ℂ) 1) := y z (mem_ball_zero_iff.mp e).le
    have a : ∀ z ∈ ball (0:ℂ) 1, F z = F 0 := by
      intro z e
      exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) 1).isPreconnected
        (fun x b ↦ (d x b).differentiableAt.differentiableWithinAt)
        (fun x b ↦ (d x b).deriv) e (mem_ball_self zero_lt_one)
    have e : F w = F 0 := by
      have b := mem_closedBall_zero_iff.mpr l
      rw [← closure_ball _ one_ne_zero] at b
      by_contra u
      obtain ⟨z,m,v⟩ := ((mem_closure_iff_frequently.mp b).and_eventually
        ((y w l).continuousAt.eventually_ne u)).exists
      exact v (a z m)
    have b : primitive p c 0 = 0 := by simp [primitive,LogMean.Post.logLine]
    dsimp only [F] at e
    rw [b,neg_zero,Complex.exp_zero,mul_one,Complex.exp_neg,← div_eq_mul_inv,
      div_eq_iff (Complex.exp_ne_zero _)] at e
    rw [div_eq_iff (whole_ne h p (by simp)),e,mul_comm]
  simp [Nat.eq_zero_of_not_pos t,whole,Exterior.empty,primitive]

public theorem product (h : Repelling c) (p : ℕ) (l : ‖w‖ ≤ 1) :
    (∏ U ∈ Collar.block p, (c-extended U w)/(c-extended U 0)) =
      Complex.exp (primitive p c w) := by
  rw [← whole_ratio h p l,Finset.prod_div_distrib,whole,Finset.prod_apply,Finset.prod_apply]
  rfl

end TracePair.Chebyshev

end
end MandelbrotArea.Periods.RadialSum
