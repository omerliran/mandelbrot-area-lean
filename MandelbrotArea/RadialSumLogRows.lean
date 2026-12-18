module

public import MandelbrotArea.RadialSumLogProjection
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
# Grouping logarithmic channels by total order
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

open scoped Classical

@[expose] public def periods (n : ℕ) := n.divisors.filter (2 < ·)

@[expose] public def row (n : ℕ) := (periods n).biUnion Collar.block

public lemma row_iff :
    U ∈ row n ↔ 2 < period U ∧ period U ∣ n ∧ 0 < n := by
  simp only [row,periods,Finset.mem_biUnion,Finset.mem_filter,Nat.mem_divisors,
    Collar.mem_block,Nat.pos_iff_ne_zero]
  constructor
  · rintro ⟨p,⟨⟨d,t⟩,e⟩,h⟩
    exact h.symm ▸ ⟨e,d,t⟩
  · exact fun ⟨e,d,t⟩ ↦ ⟨_,⟨⟨d,t⟩,e⟩,rfl⟩

public lemma separate (n : ℕ) :
    (↑(periods n) : Set ℕ).PairwiseDisjoint Collar.block := by
  intro p _ q _ h
  exact Finset.disjoint_left.mpr fun _ a b ↦
    h ((Collar.mem_block.mp a).symm.trans (Collar.mem_block.mp b))

public lemma row_count (n : ℕ) : (row n).card = ∑ p ∈ periods n, count p := by
  rw [row,Finset.card_biUnion (separate n)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [TracePair.Arithmetic.count_eq,Fintype.card_coe]

public lemma low_counts : count 1 = 1 ∧ count 2 = 1 := by
  have e := TracePair.Means.all_count one_pos
  have t := TracePair.Means.all_count zero_lt_two
  norm_num [Nat.prime_two.divisors] at e t
  omega

public theorem count_formula (t : 0 < n) :
    (row n).card + 1 + (if 2 ∣ n then 1 else 0) = 2^(n-1) := by
  have a : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,t.ne'⟩
  have b : 2 ∈ n.divisors ↔ 2 ∣ n := by simp [Nat.mem_divisors,t.ne']
  conv_lhs =>
    lhs; rhs
    rw [show 1 = ∑ p ∈ n.divisors, if p = 1 then 1 else 0 by simp [a]]
  rw [row_count,periods,Finset.sum_filter,
    show (if 2 ∣ n then 1 else 0) = ∑ p ∈ n.divisors, if p = 2 then 1 else 0 by simp [b],
    ← TracePair.Means.all_count t,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p h ↦ ?_
  have e := Nat.pos_of_mem_divisors h
  rcases lt_or_ge 2 p with u|u
  · simp [u,u.ne',show p ≠ 1 by omega]
  rcases show p = 1 ∨ p = 2 by omega with rfl|rfl <;>
    norm_num [low_counts.1,low_counts.2]

@[expose] public def channel (n : ℕ) (U : ↑components) := entry U (n / period U - 1)

public theorem row_mean (n : ℕ) :
    ∑ U ∈ row n, channel n U = ((row n).card:ℂ) * mean n := by
  rw [row_count,Nat.cast_sum,Finset.sum_mul,row,Finset.sum_biUnion (separate n)]
  refine Finset.sum_congr rfl fun p h ↦ ?_
  obtain ⟨v,e⟩ := Finset.mem_filter.mp h
  obtain ⟨d,t⟩ := Nat.mem_divisors.mp v
  have r := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero t) d) (Nat.pos_of_mem_divisors v)
  have b := block_sum e _ r
  rw [Nat.mul_div_cancel' d] at b
  exact (Finset.sum_congr rfl (fun U y ↦ by rw [channel,Collar.mem_block.mp y])).trans b

end LogMean

end
end MandelbrotArea.Periods.RadialSum
