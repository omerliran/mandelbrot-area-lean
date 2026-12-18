module

public import MandelbrotArea.RadialSumEndAverage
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
# The finite Laurent primitive at the unscaled endpoint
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

open Polynomial

@[expose] public def poly (q : ℕ) : ℂ[X] := (1-X)^(q+1)*(1+X)^(3*q-1)

public lemma degree (t : 0 < q) : (poly q).natDegree < 4*q+1 := by
  have a : ((1-X:ℂ[X])).natDegree ≤ 1 := by
    simpa using natDegree_sub_le (1:ℂ[X]) X
  have b : ((1+X:ℂ[X])).natDegree ≤ 1 := by
    simp
  refine Nat.lt_succ_of_le (natDegree_mul_le.trans ?_)
  rw [natDegree_pow,natDegree_pow]
  have h := Nat.mul_le_mul_left (q+1) a
  have y := Nat.mul_le_mul_left (3*q-1) b
  omega

public lemma poly_sum (t : 0 < q) (u : ℂ) :
    ∑ j ∈ Finset.range (4*q+1), (poly q).coeff j * u^j =
      (1-u)^(q+1)*(1+u)^(3*q-1) := by
  have y := congrArg (Polynomial.eval u) ((poly q).as_sum_range_C_mul_X_pow' (degree t))
  rw [eval_finsetSum] at y
  simpa only [poly,eval_mul,eval_pow,eval_sub,eval_one,eval_X,eval_add,eval_C] using y.symm

@[expose] public def basic (q j : ℕ) (u : ℂ) :=
  if j = q then Complex.log (-u) else u^((j:ℤ)-q) / ((j:ℂ)-q)

@[expose] public def primitive (q : ℕ) (u : ℂ) :=
  ∑ j ∈ Finset.range (4*q+1), (poly q).coeff j * basic q j u

public lemma basic_deriv (q j : ℕ) (e : -u ∈ Complex.slitPlane) :
    HasDerivAt (basic q j) (u^j / u^(q+1)) u := by
  have h : u ≠ 0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero e)
  unfold basic
  by_cases b : j = q
  · subst j
    simp only [ite_true]
    refine ((hasDerivAt_id' u).neg.clog e).congr_deriv ?_
    rw [pow_succ,Pi.neg_apply]
    field_simp
  simp only [ite_eq_right b]
  have c : (j:ℂ)-q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast b)
  refine ((hasDerivAt_zpow ((j:ℤ)-q) u (Or.inl h)).div_const ((j:ℂ)-q)).congr_deriv ?_
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,zpow_sub₀ h,zpow_sub₀ h,zpow_natCast,
    zpow_natCast,zpow_one,pow_succ]
  field_simp

public lemma primitive_deriv (t : 0 < q) (e : -u ∈ Complex.slitPlane) :
    HasDerivAt (primitive q) ((1-u)^(q+1)*(1+u)^(3*q-1) / u^(q+1)) u := by
  rw [←poly_sum t,Finset.sum_div]
  simp_rw [mul_div_assoc]
  exact HasDerivAt.fun_sum fun j _ ↦ (basic_deriv q j e).const_mul ((poly q).coeff j)

public lemma quotient (t : 0 < q) (h : u ≠ 0) :
    -((u^2-1)/(2*u^2)) * (((1+u)^2/(2*u))^(q-1)) * (((1-u^2)/2)^q) =
      (1-u)^(q+1)*(1+u)^(3*q-1) / u^(q+1) / 4^q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  have a : u^2-1 = -((1-u)*(1+u)) := by ring
  have b : 1-u^2 = (1-u)*(1+u) := by ring
  rw [a,b,Nat.succ_sub_one,show 3*(k+1)-1=3*k+2 by omega,
    show k+1+1=k+2 by omega,pow_add (1-u),pow_add (1+u),pow_add u,
    pow_mul (1+u),pow_succ _ k,pow_succ (4:ℂ) k]
  simp only [mul_pow,div_pow,←pow_mul]
  rw [Nat.mul_comm 2 k, Nat.mul_comm 3 k, pow_mul,pow_mul]
  rw [show (4:ℂ)^k=2^k*2^k by rw [←mul_pow];norm_num]
  field_simp
  ring

end TracePair.Endpoint

end
end MandelbrotArea.Periods.RadialSum
