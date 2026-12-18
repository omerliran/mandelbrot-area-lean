module

public import MandelbrotArea.RadialSumProjectFinite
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
# A precise order for each critical root in the shifted sequence
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Project

open Susceptibility
open Lauricella (K)

variable {u v : ↑centers}

@[expose] public def rank (n : ℕ) (u : ↑centers) := (n+1)/duration u - 1

@[expose] public def tangent (u : ↑centers) (i j : ℕ) (z : ℂ) :=
  dslope (inverseBranch u).g 0 z ^ i *
    (inverseBranch u).g z ^ j * deriv (inverseBranch u).g z

public lemma tangent_at (u : ↑centers) (i j : ℕ) : AnalyticAt ℂ (tangent u i j) 0 := by
  have h := (inverseBranch u).analytic _ (mem_ball_self (inverseBranch u).pos)
  exact ((h.dslope.fun_pow _).fun_mul (h.fun_pow _)).fun_mul h.deriv

public lemma shifted (h : u ∈ Susceptibility.roots n) (i j : ℕ) :
    (delta u.val ^ i) (localTrace n u.val) j =
    (duration u:ℂ) * coeff (fun z ↦ z^i * tangent u i j z) (rank n u) / (n+1:ℂ) := by
  have t := tested_root u h
    (f:=fun x ↦ (x-u.val)^i*x^j)
    (((analyticAt_id.fun_sub analyticAt_const).fun_pow _).fun_mul (analyticAt_id.fun_pow _))
  rw [evolution]
  congr 1
  refine Eq.trans ?_ (Eq.trans t ?_)
  · unfold tested
    congr 1
    funext y
    rw [basis]
    ring
  congr 2
  funext y
  have v := sub_smul_dslope (inverseBranch u).g 0 y
  rw [smul_eq_mul,sub_zero,(inverseBranch u).center] at v
  rw [← v,mul_pow,tangent]
  ring

public theorem dies (h : u ∈ Susceptibility.roots n) :
    (delta u.val ^ (rank n u + 1)) (localTrace n u.val) = 0 := by
  funext j
  rw [shifted h,coeff_shift (tangent_at _ _ _),ite_eq_right (by omega),mul_zero,zero_div]
  rfl

public theorem top (h : u ∈ Susceptibility.roots n) :
    (delta u.val ^ rank n u) (localTrace n u.val) 0 =
      (duration u:ℂ) * deriv (inverseBranch u).g 0 ^ (rank n u + 1) / (n+1:ℂ) := by
  rw [shifted h,coeff_shift (tangent_at _ _ _),ite_eq_left le_rfl,
    Nat.sub_self,Reversion.zero,tangent,dslope_same,pow_zero,mul_one,← pow_succ]

public theorem survives (h : u ∈ Susceptibility.roots n) :
    (delta u.val ^ rank n u) (localTrace n u.val) 0 ≠ 0 := by
  rw [top h]
  have t : duration u ≠ 0 := by
    intro l
    have e := root_eq h
    rw [l,zero_mul] at e
    omega
  have d : deriv (inverseBranch u).g 0 ≠ 0 :=
    right_ne_zero_of_mul_eq_one (inverseBranch u).derivative
  exact div_ne_zero (mul_ne_zero (by exact_mod_cast t) (pow_ne_zero _ d))
    (by exact_mod_cast Nat.succ_ne_zero n)

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
