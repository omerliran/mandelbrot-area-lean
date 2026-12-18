module

public import MandelbrotArea.RadialSumOffsetPair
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
# Closed evaluation on every higher Laurent diagonal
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

open Polynomial

@[expose] public def diagonal (m n : ℕ) : ℚ :=
  2^n * Project.data n (2*n+m)

public lemma input_zero (h : j < n) : Project.input n j = 0 := by
  rw [Project.input,ite_eq_right (not_le.mpr h),zero_div]

public lemma diagonal_eq (m n : ℕ) :
    diagonal m n = ∑ i ∈ Finset.range (m+1), (Split.factor i (m-i)/2) * pair i (m-i) n := by
  rw [diagonal,Project.data,trim,Finset.sum_div,Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i h ↦ ?_
    rw [Finset.mem_range] at h
    rw [show 2*n+m-(n+i)=n+(m-i) by omega,shift_weight,pair,choose,
      Nat.add_sub_of_le (show i ≤ m by omega),normalized,normalized]
    have e : (-2:ℚ)^n * (-2)^n = 2^n * 2^n := by
      rw [← mul_pow,← mul_pow,show (-2:ℚ)*(-2)=2*2 by norm_num]
    linear_combination -((2*n+m).choose (n+i):ℚ) * Split.factor i (m-i)/2 *
      Project.input n (n+i) * Project.input n (n+(m-i)) * e
  · intro i h
    rw [input_zero h,mul_zero,zero_mul]
  intro i h
  by_cases e : i ≤ 2*n+m
  · rw [input_zero (show 2*n+m-i < n by omega),mul_zero]
  rw [Nat.choose_eq_zero_of_lt (not_le.mp e),Nat.cast_zero,zero_mul,zero_mul,zero_mul]

public theorem closed_diagonal (h : 2 ≤ m) : Closed (diagonal m) := by
  let S := Finset.range (m+1)
  let F := fun i n ↦ Split.factor i (m-i)/2 * pair i (m-i) n
  refine (Closed.sum S F (fun i e ↦ ?_)).congr (fun n ↦ (diagonal_eq m n).symm)
  have t := Finset.mem_range.mp e
  exact (pairs (i:=i) (j:=m-i) (by omega)).scale _

public lemma series_eq_pair (m n : ℕ) (z : ℂ) :
    (diagonal m n:ℂ) * (arg z)^n = allPairs n (2*n+m) * (2*arg z)^n := by
  rw [diagonal,Rat.cast_mul,Project.data_eq,Rat.cast_pow,mul_pow]
  push_cast
  ring

public theorem all_higher (h : 2 ≤ m) :
    ∃ P D : ℚ[X], ∀ u ∈ domain, aeval u D ≠ 0 ∧
      HasSum (fun n ↦ allPairs n (2*n+m) * (2*arg u)^n) (aeval u P / aeval u D) := by
  obtain ⟨P,D,e⟩ := (closed_diagonal h).evaluation
  exact ⟨P,D,fun u b ↦ ⟨(e u b).1,(e u b).2.congr_fun (fun n ↦ (series_eq_pair _ _ _).symm)⟩⟩

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
