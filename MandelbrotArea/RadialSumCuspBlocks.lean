module

public import MandelbrotArea.RadialSumCuspDecay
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
# The discrepancy after removing the complete principal diagonal
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cusp

open Susceptibility Rotation Forward Transfer Deform Disk Endpoint
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

@[expose] public def group (q : ℕ) (x : ℝ) (n k : ℕ) :=
  ∑ i : Fin n, mode q x (n*k+i.val+1)

@[expose] public def drop (q : ℕ) (x : ℝ) (n k : ℕ) :=
  group q x n k - n * mode q x (n*(k+1))

@[expose] public def loss (q : ℕ) (x : ℝ) (n : ℕ) := ∑' k, drop q x n k

public lemma mode_anti_end (t : q.Prime) (h : x ∈ Ioc 0 1) (u : 0 < i) (v : i ≤ j) :
    mode q x j ≤ mode q x i := by
  rcases h.2.eq_or_lt with e|y
  · rw [e]
    exact le_of_tendsto_of_tendsto (endpoint_limit t j) (endpoint_limit t i)
      (left.mono fun _ l ↦ mode_anti t l u v)
  exact mode_anti t ⟨h.1,y⟩ u v

public lemma group_nonneg (q : ℕ) (x : ℝ) (n k : ℕ) : 0 ≤ group q x n k :=
  Finset.sum_nonneg fun _ _ ↦ mode_nonneg _ _ _

public lemma drop_nonneg (t : q.Prime) (h : x ∈ Ioc 0 1) (n k : ℕ) :
    0 ≤ drop q x n k := by
  rw [drop,sub_nonneg,block_scale,group]
  refine Finset.sum_le_sum fun i _ ↦ mode_anti_end t h (by omega) ?_
  rw [Nat.mul_succ]
  omega

public lemma drop_bound (t : q.Prime) (h : x ∈ Ioc 0 1) (n k : ℕ) :
    drop q x n k ≤ group q x n k - group q x n (k+1) := by
  rw [drop,sub_le_sub_iff_left,block_scale,group]
  rcases Nat.eq_zero_or_pos n with rfl|e
  · simp
  exact Finset.sum_le_sum fun _ _ ↦ mode_anti_end t h
    (Nat.mul_pos e (Nat.succ_pos _)) (by omega)

public lemma loss_tail_bound (t : q.Prime) (h : x ∈ Ioc 0 1) (n k m : ℕ) :
    ∑ i ∈ Finset.range m, drop q x n (i+k) ≤ group q x n k := by
  have y := Finset.sum_le_sum (s:=Finset.range m)
    (fun i _ ↦ drop_bound t h n (i+k))
  simp only [show ∀ i : ℕ, i+k+1=i+1+k by omega] at y
  refine y.trans ?_
  rw [Finset.sum_range_sub' (fun i ↦ group q x n (i+k)),zero_add]
  exact sub_le_self _ (group_nonneg _ _ _ _)

public lemma drop_sum (t : q.Prime) (h : x ∈ Ioc 0 1) (n : ℕ) :
    Summable (drop q x n) :=
  summable_of_sum_range_le (drop_nonneg t h n) (loss_tail_bound t h n 0)

public lemma loss_approx (t : q.Prime) (h : x ∈ Ioc 0 1) (n m : ℕ) :
    ∑ i ∈ Finset.range m, drop q x n i ≤ loss q x n ∧
    loss q x n ≤ (∑ i ∈ Finset.range m, drop q x n i) + group q x n m := by
  have a := drop_sum t h n
  refine ⟨a.sum_le_tsum _ (fun i _ ↦ drop_nonneg t h n i),?_⟩
  rw [loss,←a.sum_add_tsum_nat_add m]
  exact add_le_add le_rfl (le_of_tendsto
    ((summable_nat_add_iff m).mpr a).hasSum.tendsto_sum_nat
    (Eventually.of_forall (loss_tail_bound t h n m)))

public lemma loss_eq (t : q.Prime) (h : x ∈ Ioo 0 1) (e : 0 < n) :
    loss q x n = total q x - n * stride q x n := by
  have a := shift (stride_sum t h e)
  rw [mul_zero,mode_zero,sub_zero] at a
  exact ((blocks t h e).sub (a.mul_left (n:ℝ))).tsum_eq

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
