module

public import MandelbrotArea.RadialSumSplitNodal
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
# Newton inversion of the projected power sums
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Split

open Susceptibility
open Lauricella (K)

open scoped Classical
open Polynomial

public lemma powers_one (p n : ℕ) :
    (powers p 1 n:ℂ) = ∑ u : Pair p, point u^n := by
  simp only [powers_eq,mass,amplitude,map_one,one_mul]

public lemma expand_other (u : Pair p) (b : n ≤ degree p) :
    (other u).coeff (degree p-n) = ∑ i ∈ Finset.range n,
      (polynomial p).coeff (degree p-i) * point u ^ (n-i-1) := by
  induction n with
  | zero => simp [coeff_eq_zero_of_natDegree_lt (smaller u)]
  | succ n ih =>
    rw [divided u,show degree p-(n+1)+1 = degree p-n by omega,
      ih (by omega),Finset.sum_range_succ,show n+1-n-1=0 by omega,pow_zero,mul_one,
      add_comm,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i e ↦ ?_
    have t := Finset.mem_range.mp e
    rw [show n+1-i-1 = n-i-1+1 by omega,pow_succ]
    ring

public theorem newton (b : n ≤ degree p) :
    -(n:ℂ) * (polynomial p).coeff (degree p-n) =
      ∑ i ∈ Finset.range n, (polynomial p).coeff (degree p-i) * (powers p 1 (n-i):ℂ) := by
  rw [← weighted_others b]
  simp only [expand_other _ b,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i e ↦ ?_
  rw [powers_one,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have t := Finset.mem_range.mp e
  rw [mul_left_comm _ ((polynomial p).coeff _),← pow_succ',Nat.sub_add_cancel (by omega)]

@[expose] public def newtonStep (p n : ℕ) (c : ℕ → ℚ) :=
  if n = 0 then 1 else
   -(∑ i ∈ Finset.range n, c i * powers p 1 (n-i))/(n:ℚ)

@[expose] public def rows (p : ℕ) : ℕ → ℕ → ℚ
  | 0 => fun _ ↦ 0
  | n+1 => fun j ↦ newtonStep p j (rows p n)

public lemma stable (h : i < n) (b : i ≤ degree p) :
    (rows p n i:ℂ) = (polynomial p).coeff (degree p-i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [rows,newtonStep]
    split_ifs with d
    · rw [d,Nat.sub_zero,← size,coeff_natDegree,monic p]
      norm_num
    rw [Rat.cast_div,Rat.cast_neg,Rat.cast_sum,Rat.cast_natCast,div_eq_iff (by exact_mod_cast d)]
    have q : (∑ x ∈ Finset.range i, ((rows p n x * powers p 1 (i-x):ℚ):ℂ)) =
        -(i:ℂ)*(polynomial p).coeff (degree p-i) := by
      rw [newton b]
      exact Finset.sum_congr rfl fun x u ↦ by
        have t := Finset.mem_range.mp u
        rw [Rat.cast_mul,ih (by omega) (by omega)]
    rw [q]
    ring

end TracePair.Split

end
end MandelbrotArea.Periods.RadialSum
