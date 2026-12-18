module

public import MandelbrotArea.RadialSumJumpBorel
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
# The branch discontinuity of a centered multiplier integral
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Jump

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ}

@[expose] public def IsJump (f g : ℂ → ℂ) (b : ℂ) :=
  Probe f ∧ (∀ z : ℂ, z ≠ 0 → f z - reflect f z = b*g z) ∧
    ∀ (p : ℕ) {a v : ℂ}, Inside a → ‖v‖ = 1 → v ≠ 1 → Deform.mean p g a v = 0

public lemma IsJump.mean (l : IsJump f g b) (p : ℕ) (t : Inside a) (h : ‖v‖ = 1) :
    Deform.mean p f a v - Deform.mean p (reflect f) a v = b * Deform.mean p g a v := by
  rw [Deform.mean,Deform.mean,Deform.mean,← Real.circleAverage_fun_sub
    (on_slice _ t h l.1) (on_slice _ t h l.1.reflect),← smul_eq_mul,←Real.circleAverage_smul]
  apply Real.circleAverage_congr_sphere
  intro z e
  have y : ‖z‖ = 1 := by simpa using e
  simp only [Pi.smul_apply,smul_eq_mul,slice,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun V _ ↦ ?_
  have w := l.2.1 _ (factor_ne t h U V y)
  unfold factorAt at w
  rw [particle,particle,particle,←mul_sub,w,mul_left_comm]

public lemma IsJump.base (l : IsJump f g b) (p : ℕ) (t : Inside a) :
    Deform.baseline p f a = Deform.baseline p (reflect f) a ∧ Deform.baseline p g a = 0 := by
  rw [Deform.baseline,Deform.baseline,Deform.baseline]
  constructor
  · apply Real.circleAverage_congr_codiscreteWithin _ one_ne_zero
    rw [abs_one]
    filter_upwards [self_mem_codiscreteWithin _,compl_singleton_mem_codiscreteWithin (1:ℂ)]
      with v h e
    have y := mem_sphere_zero_iff_norm.mp h
    apply sub_eq_zero.mp
    rw [l.mean _ t y,l.2.2 _ t y (show v ≠ 1 from e),mul_zero]
  conv_rhs => rw [←Real.circleAverage_const (0:ℂ) (0:ℂ) 1]
  apply Real.circleAverage_congr_codiscreteWithin _ one_ne_zero
  rw [abs_one]
  filter_upwards [self_mem_codiscreteWithin _,compl_singleton_mem_codiscreteWithin (1:ℂ)]
    with v h e
  exact l.2.2 _ t (mem_sphere_zero_iff_norm.mp h) e

public lemma IsJump.kernel (l : IsJump f g b) (p : ℕ) (t : Inside a) (e : 0 < d) :
    Deform.kernel p d f a 1 - Deform.kernel p d (reflect f) a 1 = b * Deform.kernel p d g a 1 := by
  simp only [Deform.kernel,RadialSum.average,mul_one,←sub_div,←Finset.sum_sub_distrib,
    ←mul_div_assoc,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ l.mean _ t (unit e i)

public theorem IsJump.moment (l : IsJump f g b) (n : ℕ) (t : Inside a) (e : conj a = a) :
    Deform.moment n f a 1 - conj (Deform.moment n f a 1) = b * Deform.moment n g a 1 := by
  rw [reflected_moment n t,e,Deform.moment,Deform.moment,Deform.moment,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p h ↦ ?_
  have d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2)
    (Nat.dvd_of_mem_divisors h)) (divisor_pos h)
  obtain ⟨u,y⟩ := l.base p (t.pow p)
  rw [one_pow,u,y,sub_zero,←mul_sub,sub_sub_sub_cancel_right,l.kernel _ (t.pow p) d,mul_left_comm]

end TracePair.Jump

end
end MandelbrotArea.Periods.RadialSum
