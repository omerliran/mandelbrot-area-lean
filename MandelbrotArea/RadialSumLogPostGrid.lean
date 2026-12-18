module

public import MandelbrotArea.RadialSumLogPostBound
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
# Absolute summability of the period and order expansion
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

namespace Post

open scoped Classical

@[expose] public def grid (n : ℕ) := (n.divisors.erase 1).biUnion Collar.block

public lemma separate_grid (n : ℕ) :
    (↑(n.divisors.erase 1) : Set ℕ).PairwiseDisjoint Collar.block := by
  intro p _ q _ h
  exact Finset.disjoint_left.mpr fun _ a b ↦
    h ((Collar.mem_block.mp a).symm.trans (Collar.mem_block.mp b))

public lemma grid_iff :
    U ∈ grid n ↔ 1 < period U ∧ period U ∣ n ∧ 0 < n := by
  simp only [grid,Finset.mem_biUnion,Finset.mem_erase,Nat.mem_divisors,
    Collar.mem_block,Nat.pos_iff_ne_zero]
  constructor
  · rintro ⟨p,⟨u,d,t⟩,h⟩
    subst p
    exact ⟨by have := period_pos U; omega,d,t⟩
  rintro ⟨u,d,t⟩
  exact ⟨_,⟨u.ne',d,t⟩,rfl⟩

public lemma grid_count (n : ℕ) : (grid n).card ≤ 2^n := by
  by_cases t : 0 < n
  · rw [grid,Finset.card_biUnion (separate_grid n)]
    simp only [← Fintype.card_coe,← TracePair.Arithmetic.count_eq]
    apply le_trans (Finset.sum_le_sum_of_subset (f:=count) (Finset.erase_subset _ _))
    rw [TracePair.Means.all_count t]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simp [grid,show n = 0 by omega]

@[expose] public def sample (m : ℕ) (z : ℂ) (U : ↑components) (n : ℕ) :=
  if U ∈ grid n then coeff (model m U) (n/period U) * z^n else 0

public lemma sample_sum (m : ℕ) (z : ℂ) (n : ℕ) :
    HasSum (fun U ↦ sample m z U n) (total m n * z^n) := by
  convert hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _) (s:=grid n)
    (f:=fun U ↦ sample m z U n) (fun _ h ↦ ite_eq_right h) using 1
  rw [grid,total,Finset.sum_biUnion (separate_grid _),Finset.sum_mul]
  refine Finset.sum_congr rfl fun p d ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun U b ↦ ?_
  have e : U ∈ grid n := Finset.mem_biUnion.mpr ⟨p,d,b⟩
  rw [sample,ite_eq_left e,Collar.mem_block.mp b]

public lemma sample_bound (b : m ≤ 1) (z : ℂ) (U : ↑components) (n : ℕ) :
    ‖sample m z U n‖ ≤ 4^(n+1-m) * ‖z‖^n := by
  rw [sample]
  split_ifs with h
  · obtain ⟨u,d,p⟩ := grid_iff.mp h
    have e := order_bound u (Nat.div_pos (Nat.le_of_dvd p d) (period_pos U)) b
    rw [Nat.mul_div_cancel' d] at e
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right e (by positivity)
  rw [norm_zero]; positivity

public lemma finite_norm (m : ℕ) (z : ℂ) (n : ℕ) :
    HasSum (fun U ↦ ‖sample m z U n‖) (∑ U ∈ grid n, ‖sample m z U n‖) :=
  hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _)
    (fun _ h ↦ by rw [sample,ite_eq_right h,norm_zero])

public lemma majorant (b : m ≤ 1) (z : ℂ) (n : ℕ) :
    (∑' U, ‖sample m z U n‖) ≤ 4 * (8*‖z‖)^n := by
  rw [(finite_norm m z n).tsum_eq]
  apply le_trans (Finset.sum_le_sum (fun U _ ↦ sample_bound b z U n))
  rw [Finset.sum_const,nsmul_eq_mul]
  have a : ((grid n).card:ℝ) ≤ 2^n := by exact_mod_cast grid_count n
  have d : (4:ℝ)^(n+1-m) ≤ 4^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  apply le_trans (mul_le_mul a (mul_le_mul_of_nonneg_right d (pow_nonneg (norm_nonneg z) _))
    (by positivity) (by positivity))
  rw [pow_succ,show (8:ℝ) = 2*4 by norm_num,mul_pow,mul_pow]
  exact le_of_eq (by ring)

public theorem summable (b : m ≤ 1) (a : ‖z‖ < 1/8) :
    Summable (uncurry (sample m z)) := by
  have t : Summable (uncurry (fun n U ↦ sample m z U n)) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    exact ⟨fun n ↦ (finite_norm m z n).summable,
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        (majorant b z) ((summable_geometric_of_lt_one (by positivity : 0 ≤ 8*‖z‖)
          (by linarith)).mul_left 4)⟩
  exact t.prod_symm

end Post

end LogMean

end
end MandelbrotArea.Periods.RadialSum
