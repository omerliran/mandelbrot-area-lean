module

public import MandelbrotArea.RadialSumJumpReflection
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
# Conjugation of the centered multiplier projection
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

public theorem average_flip (d : ℕ) (f : ℂ → ℂ) :
    RadialSum.average d (fun v ↦ f (conj v)) = RadialSum.average d f := by
  rw [RadialSum.average,RadialSum.average]
  congr 1
  let inv := fun i : ℕ ↦ if i=0 then 0 else d-i
  have y (i : ℕ) (e : i ∈ Finset.range d) : inv i ∈ Finset.range d := by
    rw [Finset.mem_range] at *
    unfold inv
    split <;> omega
  have l (i : ℕ) (e : i ∈ Finset.range d) : inv (inv i) = i := by
    rw [Finset.mem_range] at e
    unfold inv
    split_ifs <;> omega
  refine Finset.sum_nbij' inv inv y y l l fun i e ↦ ?_
  have h := Finset.mem_range.mp e
  have t : 0 < d := by omega
  by_cases b : i=0
  · simp [inv,b]
  rw [← Complex.inv_eq_conj (unit t i),show inv i=d-i from ite_eq_right b]
  congr 1
  apply inv_eq_of_mul_eq_one_right
  rw [←pow_add,Nat.add_sub_of_le h.le,(primitive t).pow_eq_one]

public lemma reflected_kernel (p : ℕ) (t : Inside a) (e : 0 < d) (f : ℂ → ℂ) :
    conj (Deform.kernel p d f a 1) = Deform.kernel p d (reflect f) (conj a) 1 := by
  rw [Deform.kernel,Deform.kernel]
  simp only [mul_one]
  rw [← average_flip d (Deform.mean p (reflect f) (conj a)),RadialSum.average,RadialSum.average,
    map_div₀,map_sum,map_natCast]
  exact congrArg (· / (d:ℂ)) (Finset.sum_congr rfl fun i _ ↦ reflected_mean p t (unit e i) f)

public lemma reflected_base (p : ℕ) (t : Inside a) (f : ℂ → ℂ) :
    conj (Deform.baseline p f a) = Deform.baseline p (reflect f) (conj a) := by
  rw [Deform.baseline,Deform.baseline,conjugate_average]
  refine Real.circleAverage_congr_sphere fun z h ↦ ?_
  rw [reflect,reflected_mean p t (by simpa using h : ‖conj z‖ = 1),Complex.conj_conj]

public lemma conj_coefficient (p d : ℕ) :
    conj (Rotation.coefficient p d) = Rotation.coefficient p d := by
  simp only [Rotation.coefficient,Rotation.unitary,LogMean.mu,map_div₀,map_mul,map_natCast,
    Complex.conj_ofReal]
  split <;> simp

public theorem reflected_moment (n : ℕ) (t : Inside a) (f : ℂ → ℂ) :
    conj (Deform.moment n f a 1) = Deform.moment n (reflect f) (conj a) 1 := by
  rw [Deform.moment,Deform.moment,map_sum]
  refine Finset.sum_congr rfl fun p h ↦ ?_
  have b := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2)
    (Nat.dvd_of_mem_divisors h)) (divisor_pos h)
  rw [one_pow,map_mul,map_sub,conj_coefficient,reflected_base _ (t.pow _),
    reflected_kernel _ (t.pow _) b,map_pow]

end TracePair.Jump

end
end MandelbrotArea.Periods.RadialSum
