module

public import MandelbrotArea.RadialSumProjectShift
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
# The binomial convolution transports finite order to the quadratic projection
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

open Split (project)
variable {s t : ListSpace}

@[expose] public def mix (s t : ListSpace) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), (n.choose i:ℂ)*Split.weight^i*(1-Split.weight)^(n-i)*s i*t (n-i)

public lemma at_zero (s t : ListSpace) : mix s t 0 = s 0*t 0 := by simp [mix]

public lemma next_mix (s t : ListSpace) (n : ℕ) :
    mix s t (n+1) =
      Split.weight * mix (shift s) t n + (1-Split.weight)*mix s (shift t) n := by
  rw [mix,Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ',Nat.cast_add,Nat.add_sub_add_right,add_mul,
    Finset.sum_add_distrib,add_assoc]
  congr 1
  · rw [mix,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ,show shift s i = s (i+1) from rfl]
    ring
  rw [Finset.sum_range_succ,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),Nat.cast_zero]
  simp only [zero_mul,add_zero]
  rw [mix,Finset.sum_range_succ',mul_add,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i d ↦ ?_
    have h := Finset.mem_range.mp d
    rw [show shift t (n-(i+1)) = t (n-(i+1)+1) from rfl,
      show n-(i+1)+1=n-i by omega,
      show (1-Split.weight)^(n-i)=(1-Split.weight)^(n-(i+1))*(1-Split.weight) by
        rw [← pow_succ,show n-(i+1)+1=n-i by omega]]
    ring
  rw [Nat.sub_zero,Nat.sub_zero,show shift t n = t (n+1) from rfl,pow_succ]
  simp only [Nat.choose_zero_right]
  ring

public lemma transport (s t : ListSpace) (a b : ℂ) :
    delta (project a b) (mix s t) =
      Split.weight • mix (delta a s) t + (1-Split.weight) • mix s (delta b t) := by
  funext n
  rw [delta_apply,next_mix,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  simp only [mix,project,delta_apply,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show shift s i = s (i+1) from rfl,show shift t (n-i) = t (n-i+1) from rfl]
  ring

public theorem transport_power (d : (delta a ^ i) s = 0) (e : (delta b ^ j) t = 0)
    (h : i+j ≤ m+1) : (delta (project a b) ^ m) (mix s t) = 0 := by
  induction m generalizing i j s t with
  | zero =>
    have v : i=0 ∨ j=0 := by omega
    rcases v with rfl|rfl
    · simp only [pow_zero,Module.End.one_apply] at d
      funext n
      simp [mix,d]
    simp only [pow_zero,Module.End.one_apply] at e
    funext n
    simp [mix,e]
  | succ m ih =>
    by_cases p : i = 0
    · subst i
      simp only [pow_zero,Module.End.one_apply] at d
      rw [show mix s t = 0 by funext n; simp [mix,d],map_zero]
    by_cases q : j = 0
    · subst j
      simp only [pow_zero,Module.End.one_apply] at e
      rw [show mix s t = 0 by funext n; simp [mix,e],map_zero]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q
    have d' : (delta a^i) (delta a s) = 0 := by rw [← Module.End.mul_apply,← pow_succ]; exact d
    have e' : (delta b^j) (delta b t) = 0 := by rw [← Module.End.mul_apply,← pow_succ]; exact e
    rw [pow_succ,Module.End.mul_apply,transport,map_add,map_smul,map_smul,
      ih d' e (by omega),ih d e' (by omega),smul_zero,smul_zero,zero_add]

public theorem pair_order (n : ℕ) (a b : ℂ) :
    (delta (project a b) ^ (2*n+1)) (mix (localTrace n a) (localTrace n b)) = 0 :=
  transport_power (vanishes n a) (vanishes n b) (by omega)

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
