module

public import MandelbrotArea.RadialSumDeformCauchy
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
# The weighted two-branch backward sum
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

@[expose] public def branch (c y : ℂ) :=
  (IsAlgClosed.exists_pow_nat_eq (y-c) (by decide : 0 < 2)).choose

public lemma branch_sq (c y : ℂ) : (branch c y)^2 = y-c :=
  (IsAlgClosed.exists_pow_nat_eq (y-c) (by decide : 0 < 2)).choose_spec

@[expose] public def step (c : ℂ) (p : ℕ) (f : ℂ → ℂ) (y : ℂ) :=
  let u := branch c y
  (2*u)^p * f u + (2*(-u))^p * f (-u)

public theorem two_values (h : quad c z = w) (p : ℕ) (f : ℂ → ℂ) :
    step c p f w = (2*z)^p * f z + (2*(-z))^p * f (-z) := by
  have u : branch c w ^ 2 = z^2 := by rw [branch_sq,←h,quad,add_sub_cancel_right]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp u with g|g
  · simp only [step,g]
  simp only [step,g,neg_neg,add_comm]

@[expose] public def back (c : ℂ) (p n : ℕ) (f : ℂ → ℂ) := (step c p)^[n] f

public lemma back_succ (c : ℂ) (p n : ℕ) (f : ℂ → ℂ) :
    back c p (n+1) f = step c p (back c p n f) := iterate_succ_apply' _ _ _

public lemma back_add (c : ℂ) (p n : ℕ) (f g : ℂ → ℂ) (z : ℂ) :
    back c p n (fun w ↦ f w + g w) z = back c p n f z + back c p n g z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [back_succ]
    simp only [step,ih]
    ring

public lemma back_mul (c : ℂ) (p n : ℕ) (b : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    back c p n (fun w ↦ b * f w) z = b * back c p n f z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [back_succ]
    simp only [step,ih]
    ring

public lemma back_sum {α : Type*} (s : Finset α) (c : ℂ) (p n : ℕ)
    (F : α → ℂ → ℂ) (z : ℂ) :
    back c p n (fun w ↦ ∑ i ∈ s, F i w) z = ∑ i ∈ s, back c p n (F i) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [back_succ]
    change step c p (back c p n (fun w ↦ ∑ i ∈ s, F i w)) z =
      ∑ i ∈ s, step c p (back c p n (F i)) z
    simp only [step,ih,Finset.mul_sum,Finset.sum_add_distrib]

public theorem back_zero (p : ℕ) (h : ∀ x, Periods.point c x n = z → f x = 0) :
    back c p n f z = 0 := by
  induction n generalizing z with
  | zero => exact h z rfl
  | succ n ih =>
    have u (x : ℂ) (b : x^2 = z-c) : back c p n f x = 0 := by
      refine ih (fun y e ↦ h y ?_)
      rw [point_step,e,quad,b,sub_add_cancel]
    rw [back_succ,step]
    rw [u _ (branch_sq c z),u _ ((neg_sq _).trans (branch_sq c z))]
    ring

public theorem back_single (p : ℕ) (d : mulAt c z n ≠ 0)
    (h : ∀ x, Periods.point c x n = Periods.point c z n → x ≠ z → f x = 0) :
    back c p n f (Periods.point c z n) = mulAt c z n ^ p * f z := by
  induction n with
  | zero => change f z = (1:ℂ)^p * f z; rw [one_pow,one_mul]
  | succ n ih =>
    have v : back c p n f (-Periods.point c z n) = 0 := by
      refine back_zero p fun x e ↦ h x ?_ ?_
      · rw [point_step,point_step,e,quad,quad,neg_sq]
      rintro rfl
      exact point_nonzero d n n.lt_succ_self (neg_eq_self.mp e.symm)
    have l := ih (earlier_nonzero d n (by omega))
      (fun x e ↦ h x (by rw [point_step,point_step,e]))
    rw [back_succ,two_values (point_step c z n).symm,l,v,mul_zero,add_zero,
      mulAt_step,mul_pow (2*Periods.point c z n),mul_assoc]

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
