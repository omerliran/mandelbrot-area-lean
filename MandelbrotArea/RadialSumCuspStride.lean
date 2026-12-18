module

public import MandelbrotArea.RadialSumCuspOrder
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
# Comparing arithmetic subsequences of cusp modes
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

@[expose] public def total (q : ℕ) (x : ℝ) := ∑' j, mode q x j

public lemma total_nonneg (q : ℕ) (x : ℝ) : 0 ≤ total q x :=
  tsum_nonneg (mode_nonneg q x)

public theorem total_sum (t : q.Prime) (h : x ∈ Ioo 0 1) :
    HasSum (mode q x) (total q x) := by
  have y : ‖x‖ < 1 := by rw [Real.norm_of_nonneg h.1.le];exact h.2
  have g := summable_pow_mul_geometric_of_norm_lt_one 1 y
  have c := (summable_geometric_of_lt_one h.1.le h.2).mul_right
    (∑' m : ℕ, (m:ℝ)^1*x^m)
  suffices Summable (mode q x) from this.hasSum
  refine Summable.of_nonneg_of_le (mode_nonneg q x) (fun j ↦ ?_) c
  refine hasSum_le (fun m ↦ ?_) (mode_series t h j).hasSum (g.hasSum.mul_left (x^j))
  rw [pow_one]
  have e := h.1
  by_cases i : j ≤ m
  · rw [pow_right_comm x,mul_comm (m:ℝ),←mul_assoc,sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one e.le h.2.le i)
      (by positivity)) (energy_bound t _ _) (energy_nonneg _ _ _) (by positivity)
  simp only [energy,coin,binom,ite_eq_right i,zero_mul,zero_div,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,mul_zero]
  positivity

public lemma first_bound (t : q.Prime) (h : x ∈ Ioo 0 1) : mode q x 1 ≤ mean q := by
  have g := mean_sum t one_pos
  rw [Nat.cast_one,one_mul] at g
  refine hasSum_le (fun m ↦ ?_) (mode_series t h 1).hasSum g
  have f : prob q 1 m ≤ 1 := by
    rw [←(prob_sum t one_pos).tsum_eq]
    exact (prob_sum t one_pos).summable.le_tsum m (fun j _ ↦ prob_nonneg t.pos 1 j)
  have e : energy q 1 m = m * prob q 1 m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with rfl|u
    · simp [energy]
    simp only [energy,prob,Nat.cast_one]
    field_simp
  rw [e]
  refine (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ h.1.le h.2.le))).trans ?_
  exact mul_le_mul_of_nonneg_left (sq_le (prob_nonneg t.pos _ _) f) (by positivity)

@[expose] public def stride (q : ℕ) (x : ℝ) (n : ℕ) := ∑' j, mode q x (n*j)

public lemma stride_zero (q : ℕ) (x : ℝ) : stride q x 0 = 0 := by simp [stride,mode_zero]

public lemma stride_sum (t : q.Prime) (h : x ∈ Ioo 0 1) (e : 0 < n) :
    HasSum (fun j ↦ mode q x (n*j)) (stride q x n) :=
  ((total_sum t h).summable.comp_injective (i:=fun j ↦ n*j)
    (fun _ _ i ↦ Nat.mul_left_cancel e i)).hasSum

public lemma stride_nonneg (q : ℕ) (x : ℝ) (n : ℕ) : 0 ≤ stride q x n :=
  tsum_nonneg fun _ ↦ mode_nonneg _ _ _

public lemma shift {g : ℕ → ℝ} {y : ℝ} (s : HasSum g y) :
    HasSum (fun j ↦ g (j+1)) (y-g 0) := by
  apply ((summable_nat_add_iff 1).mpr s.summable).hasSum_iff.mpr
  rw [←s.tsum_eq,s.summable.tsum_eq_zero_add,add_sub_cancel_left]

public lemma blocks (t : q.Prime) (h : x ∈ Ioo 0 1) (e : 0 < n) :
    HasSum (fun k ↦ ∑ i : Fin n, mode q x (n*k+i.val+1)) (total q x) := by
  have g := shift (total_sum t h)
  rw [mode_zero,sub_zero] at g
  let _ : NeZero n := ⟨e.ne'⟩
  have a := (Nat.divModEquiv n).symm.hasSum_iff.mpr g
  refine a.prod_fiberwise fun k ↦ ?_
  simpa only [comp_apply,Nat.divModEquiv_symm_apply,mul_comm k] using
    hasSum_fintype (fun i : Fin n ↦ mode q x (n*k+i.val+1))

public lemma block_scale (n : ℕ) (x : ℝ) : (n:ℝ) * x = ∑ _i : Fin n, x := by simp

public lemma stride_upper (t : q.Prime) (h : x ∈ Ioo 0 1) (e : 0 < n) :
    (n:ℝ) * stride q x n ≤ total q x := by
  have a := shift (stride_sum t h e)
  rw [mul_zero,mode_zero,sub_zero] at a
  refine hasSum_le (fun k ↦ ?_) (a.mul_left (n:ℝ)) (blocks t h e)
  rw [block_scale]
  refine Finset.sum_le_sum fun i _ ↦ mode_anti t h (by omega) ?_
  rw [Nat.mul_succ]
  omega

public lemma stride_lower (t : q.Prime) (h : x ∈ Ioo 0 1) (e : 0 < n) :
    total q x ≤ (n:ℝ) * (mean q + stride q x n) := by
  have a := (stride_sum t h e).add
    (hasSum_ite_eq (0:ℕ) (mean q))
  rw [add_comm] at a
  refine hasSum_le (fun k ↦ ?_) (blocks t h e) (a.mul_left (n:ℝ))
  rw [block_scale]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl|p
  · simp only [mul_zero,mode_zero,ite_true,zero_add]
    exact (mode_anti t h one_pos (by omega)).trans (first_bound t h)
  simp only [p.ne',ite_false,add_zero]
  exact mode_anti t h (Nat.mul_pos e p) (by omega)

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
