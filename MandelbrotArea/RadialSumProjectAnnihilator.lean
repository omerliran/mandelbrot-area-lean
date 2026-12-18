module

public import MandelbrotArea.RadialSumProjectDisplacement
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
# The recurrence ideal of a projected pair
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

open Polynomial
variable {s : ListSpace} {P : ℂ[X]}

@[expose] public def recurs (s : ListSpace) (P : ℂ[X]) : Prop := aeval shift P s = 0

public lemma recurs.substitute (h : recurs s P) (Q : ℂ[X]) :
    recurs (aeval shift Q s) P := by
  unfold recurs at *
  rw [← Module.End.mul_apply,← map_mul,mul_comm,map_mul,Module.End.mul_apply,h,map_zero]

public lemma recurs.multiple (h : recurs s P) {Q : ℂ[X]} (l : P ∣ Q) :
    recurs s Q := by
  obtain ⟨R,rfl⟩ := l
  unfold recurs at *
  rw [mul_comm,map_mul,Module.End.mul_apply,h,map_zero]

public lemma recurs.root_of_eigen (h : recurs s P) (e : delta a s = 0) (d : s 0 ≠ 0) :
    X - C a ∣ P := by
  have u : recurs s (X - C a) := e
  have t : recurs s (P-C (P.eval a)) := u.multiple X_sub_C_dvd_sub_C_eval
  unfold recurs at t h
  rw [map_sub,aeval_C,LinearMap.sub_apply,Module.algebraMap_end_apply,h,
    zero_sub,neg_eq_zero] at t
  have y := congrFun t 0
  rw [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at y
  exact dvd_iff_isRoot.mpr ((mul_eq_zero.mp y).resolve_right d)

public lemma recurs.first_factor (e : (delta a ^ (k+1)) s = 0)
    (d : (delta a ^ k) s 0 ≠ 0) (h : recurs s P) : X - C a ∣ P := by
    apply (h.substitute ((X-C a)^k)).root_of_eigen
    · rw [map_pow,← delta,← Module.End.mul_apply,← pow_succ']
      exact e
    rw [map_pow,← delta]
    exact d

public theorem exact_dvd (e : (delta a ^ (k+1)) s = 0)
    (d : (delta a ^ k) s 0 ≠ 0) (h : recurs s P) : (X - C a) ^ (k+1) ∣ P := by
  induction k generalizing P s with
  | zero => rw [Nat.zero_add,pow_one]; exact h.first_factor e d
  | succ k ih =>
    obtain ⟨Q,rfl⟩ := h.first_factor e d
    rw [pow_succ',mul_dvd_mul_iff_left (X_sub_C_ne_zero _)]
    have t : recurs (delta a s) Q := by
      unfold recurs at h
      rw [mul_comm,map_mul,Module.End.mul_apply] at h
      exact h
    have e' : (delta a ^ (k+1)) (delta a s) = 0 := by
      rw [← Module.End.mul_apply,← pow_succ]; exact e
    have d' : (delta a ^ k) (delta a s) 0 ≠ 0 := by
      rw [← Module.End.mul_apply,← pow_succ]; exact d
    exact ih e' d' t

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
