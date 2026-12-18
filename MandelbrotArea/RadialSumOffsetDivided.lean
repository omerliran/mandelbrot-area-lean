module

public import MandelbrotArea.RadialSumOffsetCatalan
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
# Closed summation of a single exceptional denominator at all offsets from two on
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

open Laurent (RationalOn Q)

@[expose] public def primitive (m : ℕ) (z : ℂ) :=
  (1-z)⁻¹^(m+1)/(m+1:ℂ)

public lemma number (m : ℕ) : (m+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m

public lemma primitive_deriv (m : ℕ) (h : 1-z ≠ 0) :
    deriv (primitive m) z = (1-z)⁻¹^(m+2) := by
  unfold primitive
  rw [((((hasDerivAt_id' z).const_sub 1).fun_inv h).fun_pow (m+1) |>.div_const
    (m+1:ℂ)).deriv]
  push_cast
  rw [pow_add]
  have d := number m
  field_simp

@[expose] public def lifted (m : ℕ) (z : ℂ) := primitive m (branch z)

public lemma analytic_lifted (m : ℕ) : AnalyticOnNhd ℂ (lifted m) disc :=
  fun z h ↦ (((analyticAt_const.fun_sub (analytic_branch _ h)).fun_inv (first_unit z)).fun_pow
    _).fun_div analyticAt_const (number m)

public lemma lifted_coeff (m n : ℕ) :
    coeff (lifted m) (n+1) = ((2*n+(m+2)).choose n:ℂ)/(n+1:ℂ) := by
  have t : (fun z ↦ lifted m (z*(1-z))) =ᶠ[𝓝 0] primitive m := by
    filter_upwards [local_arg] with z d
    change primitive m (branch (arg z)) = _
    rw [undo d.1 d.2]
  rw [eq_div_iff (number _),mul_comm,Reversion.invert first_at (by norm_num)
    (analytic_lifted m _ at_zero) t,
    show 2*n+(m+2)=m+2+n+n by omega,← Reversion.binomial]
  apply coeff_congr
  filter_upwards [local_arg] with z h
  rw [primitive_deriv m (first_ne h.2),← pow_add,show m+2+(n+1)=m+2+n+1 by omega]

public lemma rational_lifted (m : ℕ) :
    RationalOn domain (fun z ↦ lifted m (arg z)) := by
  have t := (RationalOn.const Q.one_mem).div rational_first (fun _ h ↦ first_ne h.2.1)
  exact transfer ((t.pow (m+1)).div
    (RationalOn.const (Q.add_mem (Laurent.q_nat m) Q.one_mem)) (fun _ _ ↦ number m))
    (fun z h ↦ by rw [one_div,lifted,primitive,undo h.1 h.2.1])

public theorem divided (m : ℕ) : Closed (fun n ↦ choose 0 (m+2) n / (n+1:ℚ)) := by
  have h := analytic_lifted m
  refine ⟨dslope (lifted m) 0,⟨fun _ p ↦ (h _ p).dslope,fun n ↦ ?_⟩,?_⟩
  · rw [Reversion.divided (h _ at_zero),lifted_coeff]
    simp only [choose,Nat.zero_add,Nat.add_zero,Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_one]
  have d : lifted m 0 ∈ Q := by
    rw [lifted,branch_zero,primitive,sub_zero,inv_one,one_pow]
    exact Q.div_mem Q.one_mem (Q.add_mem (Laurent.q_nat m) Q.one_mem)
  apply transfer (((rational_lifted _).sub (RationalOn.const d)).div rational_arg
    (fun _ p ↦ arg_ne p))
  intro z p
  rw [dslope_of_ne _ (arg_ne p),slope_def_field,sub_zero]

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
