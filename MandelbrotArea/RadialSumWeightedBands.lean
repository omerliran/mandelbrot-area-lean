module

public import MandelbrotArea.RadialSumWeightedFactors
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
# Removing successive powers from a dyadic series
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
variable {ι : Type*} {F : ι → ℝ} {N : ι → ℕ}

@[expose] public def factor (k j : ℕ) (t : ℝ) :=
  if k ≤ j then t^(j-k) else 0

@[expose] public def tail (N : ι → ℕ) (F : ι → ℝ) (k : ℕ) (t : ℝ) :=
  ∑' i, factor k (N i) t * F i

public lemma factor_zero (k j : ℕ) : factor k j 0 = if j = k then 1 else 0 := by
  rcases lt_trichotomy k j with h|h|h
  · simp [factor,h.le,h.ne',zero_pow (Nat.sub_pos_of_lt h).ne']
  · simp [factor,h]
  simp [factor,h.not_ge,h.ne]

public lemma factor_bound (a : 0 ≤ t) (b : t ≤ 1) (k j : ℕ) :
    ‖factor k j t‖ ≤ 1 := by
  rw [Real.norm_eq_abs,factor]
  split
  · rw [abs_of_nonneg (pow_nonneg a _)]
    exact pow_le_one₀ a b
  norm_num

public lemma factor_step (k j : ℕ) (t : ℝ) :
    factor k j t = factor k j 0 + t*factor (k+1) j t := by
  rw [factor_zero]
  rcases lt_trichotomy k j with h|h|h
  · simp only [factor,h.le,ite_true,h.ne',ite_false,show k+1 ≤ j by omega,zero_add]
    rw [show j-k = j-(k+1)+1 by omega,pow_succ']
  · simp [factor,h]
  simp [factor,show ¬k+1 ≤ j by omega,h.ne,h.not_ge]

public lemma tail_sum (s : Summable F) (a : 0 ≤ t) (b : t ≤ 1) (N : ι → ℕ) (k : ℕ) :
    HasSum (fun i ↦ factor k (N i) t * F i) (tail N F k t) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded s.norm
  intro i
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (factor_bound a b _ _)

public lemma tail_continuous (s : Summable F) (N : ι → ℕ) (k : ℕ) :
    ContinuousOn (tail N F k) (Icc 0 1) := by
  apply continuousOn_tsum (f:=fun i t ↦ factor k (N i) t * F i) _ s.norm
  · intro i t a
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (factor_bound a.1 a.2 _ _)
  intro i
  have h : Continuous (factor k (N i)) := by
    unfold factor
    by_cases u : k ≤ N i
    · simp only [u,ite_true]
      exact continuous_id.pow _
    simp only [u,ite_false]
    exact continuous_const
  exact (h.mul continuous_const).continuousOn

public theorem tail_step (s : Summable F) (a : 0 ≤ t) (b : t ≤ 1) (N : ι → ℕ) (k : ℕ) :
    tail N F k t = tail N F k 0 + t*tail N F (k+1) t := by
  apply (tail_sum s a b N k).unique
  refine ((tail_sum s le_rfl zero_le_one N k).add
    ((tail_sum s a b N (k+1)).mul_left t)).congr_fun fun i ↦ ?_
  rw [factor_step k (N i) t,add_mul,mul_assoc]

end Weighted

end
end MandelbrotArea.Periods.RadialSum
