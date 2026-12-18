module

public import MandelbrotArea.RadialSumForwardLagrange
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
# Triangular polynomial action of the weighted transfer operator
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Forward

open Susceptibility
open Lauricella (K)

open Polynomial

@[expose] public def factor (p m j : ℕ) : ℂ :=
  2^(p+1) * (-1:ℂ)^((p+m)/2-j) * (((p+m)/2).choose j:ℂ)

@[expose] public def atom (p m j : ℕ) (c : ℂ) := factor p m j * c^((p+m)/2-j)

public lemma on_monomial (p m : ℕ) (c z : ℂ) :
    step c p (·^m) z = if Even (p+m) then
      ∑ j ∈ Finset.range ((p+m)/2+1), atom p m j c * z^j else 0 := by
  rw [step]
  simp only [mul_pow,mul_assoc,← pow_add]
  split_ifs with e
  · have t : p+m = 2*((p+m)/2) := by rw [Nat.even_iff] at e; omega
    have y : (branch c z)^(p+m) = (z+ -c)^((p+m)/2) := by
      conv_lhs => rw [t,pow_mul,branch_sq]
      rw [sub_eq_add_neg]
    rw [e.neg_pow,y,add_pow,← mul_add,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [atom,factor,neg_pow,pow_succ (2:ℂ)]
    ring
  rw [(Nat.not_even_iff_odd.mp e).neg_pow]
  ring

@[expose] public def image (c : ℂ) (p : ℕ) : ℕ → ℕ → ℂ[X]
  | 0,m => X^m
  | n+1,m => if Even (p+m) then
      ∑ j ∈ Finset.range ((p+m)/2+1), C (atom p m j c) * image c p n j else 0

public lemma image_eval (c z : ℂ) (p n m : ℕ) :
    (image c p n m).eval z = back c p n (·^m) z := by
  induction n generalizing m with
  | zero => rw [image,eval_pow,eval_X]; rfl
  | succ n ih =>
    change _ = back c p n (step c p (·^m)) z
    rw [image,funext (on_monomial p m c)]
    split_ifs
    · simp only [eval_finsetSum,eval_mul,eval_C,ih,back_sum,back_mul]
    rw [eval_zero]
    exact (back_zero _ (fun _ _ ↦ rfl)).symm

public theorem bounded (v : p ≤ d) (u : m ≤ d) (c : ℂ) (n : ℕ) :
    (image c p n m).natDegree ≤ d := by
  induction n generalizing m with
  | zero => simpa only [image,natDegree_X_pow] using u
  | succ n ih =>
    rw [image]
    split
    · refine natDegree_sum_le_of_forall_le _ _ fun j h ↦
        (natDegree_C_mul_le _ _).trans (ih ?_)
      rw [Finset.mem_range] at h
      omega
    rw [natDegree_zero]
    omega

public theorem strict (u : m < p) (c : ℂ) (n : ℕ) :
    (image c p n m).natDegree < p := by
  induction n generalizing m with
  | zero => simpa only [image,natDegree_X_pow] using u
  | succ n ih =>
    rw [image]
    split
    · suffices (∑ j ∈ Finset.range ((p+m)/2+1), C (atom p m j c) * image c p n j).natDegree ≤ p-1 by omega
      refine natDegree_sum_le_of_forall_le _ _ fun j h ↦ (natDegree_C_mul_le _ _).trans ?_
      rw [Finset.mem_range] at h
      exact Nat.le_sub_one_of_lt (ih (by omega))
    rw [natDegree_zero]
    omega

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
