module

public import MandelbrotArea.RadialSumCandidateOrbitMass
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
# A normalized formula for the second inverse coefficient at any center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Orbit

namespace Quadratic

/-- Half the second parameter derivative of the critical value. -/
@[expose] public def bend (a : ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => 2*critical n a*bend a n + deriv (critical n) a ^ 2

/-- Parameter derivative of the dynamical derivative. -/
@[expose] public def mixed (a : ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => 2*critical n a*mixed a n + 2*deriv (critical n) a*dyn a n

@[expose] public def numerator (a : ℂ) (n : ℕ) :=
  mixed a n * deriv (critical n) a + dyn a n * bend a n +
    (dyn a n)^2 * deriv (critical n) a ^ 2

open Jet

private lemma propagate (X : Row) (h : X 0 = (a,0)) (n : ℕ) :
    Jet.step X (n+1) 0 = (critical n a,0) ∧
    Jet.step X (n+1) 1 = (deriv (critical n) a * (X 1).1,2*dyn a n*(X 1).2) ∧
    Jet.step X (n+1) 2 = (deriv (critical n) a * (X 2).1 + bend a n*(X 1).1^2 +
      dyn a n * (X 1).2^2,2*dyn a n*(X 2).2 + 2*mixed a n*(X 1).1*(X 1).2) := by
  induction n with
  | zero =>
    norm_num [Jet.step,Jet.conv,critical,dyn,orbit,bend,mixed,Finset.sum_range_succ,h]
    ring
  | succ n ih =>
    rw [Jet.step,param_succ,dyn_succ,bend,mixed,critical]
    norm_num [Jet.conv,Finset.sum_range_succ,h,ih.1,ih.2.1,ih.2.2]
    repeat' constructor
    all_goals ring

private lemma eliminate (j d e k u v z w : ℂ)
    (a : d*u=z) (b : 2*j*z=1) (c : d*v+e*u^2+j*z^2=w)
    (f : 2*j*w+2*k*u*z=0) :
    (2*j*d)^3*v = -2*(k*d + j*e + j^2*d^2) := by
  subst z w
  let P := 2*j*d
  let Q := k*d+j*e+j^2*d^2
  have t : P*u=1 := by unfold P; rw [mul_assoc]; exact b
  have g : P*v+2*Q*u^2=0 := by
    unfold P Q
    linear_combination f
  change P^3*v = -2*Q
  linear_combination P^2*g - 2*Q*(P*u+1)*t

public theorem second (a : ↑centers) :
    centerDerivative a.val (index a)^3 * coefficient a 2 =
      -2*numerator a.val (index a) := by
  let B := inverseBranch a
  let X := input B.g B.p
  have h : X 0 = (a.val,0) := by simp [X,input,coeff,B.center,B.marked]
  obtain ⟨_,b,d⟩ := propagate X h (index a)
  rw [show X = input B.g B.p from rfl,step_equation,Prod.mk.injEq] at b d
  exact eliminate _ _ _ _ (X 1).1 (X 2).1 (X 1).2 (X 2).2
    b.1.symm b.2.symm d.1.symm d.2.symm

public lemma second_norm (a : ↑centers) :
    ‖centerDerivative a.val (index a)‖^6 * ‖coefficient a 2‖^2 =
      4*‖numerator a.val (index a)‖^2 := by
  have r := congrArg norm (second a)
  rw [norm_mul,norm_pow,norm_mul,norm_neg,show ‖(2:ℂ)‖=2 by norm_num] at r
  convert congrArg (fun x : ℝ ↦ x^2) r using 1 <;> ring

public theorem area (a : ↑centers) {u v : ℝ}
    (f : u*‖centerDerivative a.val (index a)‖^2 ≤ 1)
    (g : v*‖centerDerivative a.val (index a)‖^6 ≤ 8*‖numerator a.val (index a)‖^2) :
    (u+v)*π ≤ volume.real (componentOf a).val := by
  have l := centerDerivative_ne (index_spec a).1 (index_spec a).2
  have t := norm_pos_iff.mpr l
  have e : u ≤ ‖coefficient a 1‖^2 := by
    rw [coefficient_one,norm_inv,inv_pow,← one_div]
    exact (le_div_iff₀ (pow_pos t _)).mpr f
  have r : v ≤ 2*‖coefficient a 2‖^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos t 6)
    have w := second_norm a
    linarith
  have m := (center_hasSum a).summable.sum_le_tsum ({1,2} : Finset ℕ)
    (fun n _ ↦ by unfold centerTerm; positivity)
  rw [Finset.sum_pair (by decide : (1:ℕ) ≠ 2),(center_hasSum a).tsum_eq,centerTerm,
    centerTerm] at m
  push_cast at m
  linarith [mul_le_mul_of_nonneg_left e Real.pi_pos.le,
    mul_le_mul_of_nonneg_left r Real.pi_pos.le]

public theorem reflected (z : ℂ) (n : ℕ) :
    critical n (conj z) = conj (critical n z) ∧
    dyn (conj z) n = conj (dyn z n) ∧
    deriv (critical n) (conj z) = conj (deriv (critical n) z) ∧
    bend (conj z) n = conj (bend z n) ∧
    mixed (conj z) n = conj (mixed z n) := by
  induction n with
  | zero => simp [critical,dyn,orbit,bend,mixed]
  | succ n h =>
    rw [dyn_succ,dyn_succ,param_succ,param_succ,bend,bend,mixed,mixed]
    simp [critical,h,map_ofNat]

public theorem conjugate_num (z : ℂ) (n : ℕ) :
    numerator (conj z) n = conj (numerator z n) := by
  simp [numerator,reflected z n]

end Quadratic

end Candidate.Orbit

end
end MandelbrotArea.Periods.RadialSum
