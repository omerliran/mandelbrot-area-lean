module

public import MandelbrotArea.RadialSumShiftOperator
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
# Summing all common descendants in the Hilbert space of coefficients
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine.Flow

@[expose] public def signal (x : Space) := x - shift x

@[expose] public def correlation (d : Space) (n : ℕ) :=
  inner ℝ d (shift^[n+1] d)

public lemma rate : ratio < 1 := ratio_half.trans (by norm_num)

public theorem iterate_size (x : Space) (n : ℕ) :
    ‖shift^[n] x‖ = ratio^n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',shift_size,ih,pow_succ',mul_assoc]

public lemma iterate_sub (x y : Space) (n : ℕ) :
    shift^[n] (x-y) = shift^[n] x - shift^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,shift_sub,iterate_succ_apply',iterate_succ_apply']

public lemma interaction_bound (x y : Space) (n : ℕ) :
    ‖inner ℝ x (shift^[n+1] y)‖ ≤ ratio^n * (ratio * (‖x‖ * ‖y‖)) := by
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [iterate_size,pow_succ]
  ring

public lemma interactions (x y : Space) :
    Summable (fun n ↦ inner ℝ x (shift^[n+1] y)) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one ratio_nonneg rate).mul_right _)
    (interaction_bound x y)

public lemma correlation_sum (x : Space) :
    HasSum (correlation (signal x)) (inner ℝ (signal x) (shift x)) := by
  have b : Summable (correlation (signal x)) := interactions _ _
  rw [hasSum_iff_tendsto_nat_of_summable_norm b.norm]
  have a (n : ℕ) : (∑ i ∈ Finset.range n, correlation (signal x) i) =
      inner ℝ (signal x) (shift x) - inner ℝ (signal x) (shift^[n+1] x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,correlation,show shift^[n+1+1] x = shift^[n+1] (shift x)
        from iterate_succ_apply shift (n+1) x]
      have t : shift^[n+1] (signal x) = shift^[n+1] x - shift^[n+1] (shift x) :=
        iterate_sub _ _ _
      rw [t,inner_sub_right]
      ring
  simpa only [a,sub_zero] using
    (tendsto_const_nhds (x:=inner ℝ (signal x) (shift x))).sub
      (interactions (signal x) x).tendsto_atTop_zero

public theorem potential (x : Space) :
    (1-factor)*‖x‖^2 = ‖signal x‖^2 + 2 * ∑' n, correlation (signal x) n := by
  rw [(correlation_sum x).tsum_eq,signal,norm_sub_sq_real,inner_sub_left,
    real_inner_self_eq_norm_sq,shift_norm]
  ring

public theorem lag_identity (x : Space) (n : ℕ) :
    (1-factor)*‖x‖^2 -
      (‖signal x‖^2 + 2*∑ i ∈ Finset.range n, correlation (signal x) i) =
        2 * inner ℝ (signal x) (shift^[n+1] x) := by
  have b := correlation_sum x
  rw [potential,b.tsum_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,correlation]
    have e : shift^[n+1] (signal x) = shift^[n+1] x - shift^[n+1+1] x :=
      (iterate_sub x (shift x) _).trans (by rw [iterate_succ_apply shift (n+1)])
    rw [e,inner_sub_right]
    linarith only [ih]

public theorem lag_error (x : Space) (n : ℕ) :
    ‖(1-factor)*‖x‖^2 -
      (‖signal x‖^2 + 2*∑ i ∈ Finset.range n, correlation (signal x) i)‖ ≤
        2*ratio^(n+1)*‖signal x‖*‖x‖ := by
  rw [lag_identity,norm_mul,show ‖(2:ℝ)‖ = 2 by norm_num]
  refine (mul_le_mul_of_nonneg_left (interaction_bound (signal x) x n)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

end Affine.Flow

end
end MandelbrotArea.Periods.RadialSum
