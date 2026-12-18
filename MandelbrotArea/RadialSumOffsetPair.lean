module

public import MandelbrotArea.RadialSumOffsetDivided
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
# Rational summation for every product away from the first two diagonals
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

@[expose] public def pair (i j n : ℕ) :=
  choose i j n * normalized i n * normalized j n

public lemma swapped (i j : ℕ) : pair i j = pair j i := by
  funext n
  rw [pair,pair,choose,choose,Nat.add_comm j i,
    Nat.choose_symm_of_eq_add (show 2*n+(i+j)=n+i+(n+j) by omega)]
  ring

public theorem both (i j : ℕ) : Closed (pair (i+1) (j+1)) := by
  refine ((choose_all (i+1) (j+1)).polynomial (model i * model j)).tail
    (2*(i+j+2)) (fun n h ↦ ?_)
  rw [eval_mul,eventual (by omega),eventual (by omega),pair]
  ring

public theorem edge (m : ℕ) : Closed (pair 0 (m+2)) := by
  refine (((divided m).polynomial (model (m+1))).scale (1/2)).tail
    (2*(m+2)) (fun n h ↦ ?_)
  rw [eventual (by omega),pair,origin]
  field_simp

public theorem pairs (h : 2 ≤ i+j) : Closed (pair i j) := by
  rcases i with _|i
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
    rw [Nat.add_comm]
    exact edge _
  rcases j with _|j
  · rw [swapped]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact edge m
  exact both _ _

public lemma shift_weight (n i j : ℕ) :
    Split.factor (n+i) (n+j) = 2^n * Split.factor i j := by
  rw [Split.factor,Split.factor,Nat.add_min_add_left,Nat.add_max_add_left,
    Nat.add_sub_add_left,pow_add,mul_assoc]

public lemma trim {F : ℕ → ℚ}
    (h : ∀ i < n, F i = 0) (t : ∀ i > n+m, F i = 0) :
    ∑ i ∈ Finset.range (2*n+m+1), F i = ∑ i ∈ Finset.range (m+1), F (n+i) := by
  rw [show 2*n+m+1=n+((m+1)+n) by omega,Finset.sum_range_add,Finset.sum_range_add,
    Finset.sum_eq_zero (s:=Finset.range n) (fun i e ↦ h i (Finset.mem_range.mp e)),zero_add,
    Finset.sum_eq_zero (s:=Finset.range n) (f:=fun i ↦ F (n+(m+1+i))) (fun i _ ↦ t _ (by omega)),
    add_zero]

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
