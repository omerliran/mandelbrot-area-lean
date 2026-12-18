module

public import MandelbrotArea.RadialSumDeformResolvent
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
# Absolute convergence across powers and period groups for the geometric kernel
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Deform

open Susceptibility
open Lauricella (K)
open Rotation

@[expose] public def allowance (q : ℕ) (z : ℂ) (m : ℕ) :=
  ‖speed q z‖^m * (π * (length (q+m-1):ℝ)^3 * cost (q+m-1))

public theorem allowance_sum (t : Wide q z) : Summable (allowance q z) := by
  have h : ‖‖speed q z‖*4‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact speed_bound t
  have u := (summable_pow_mul_geometric_of_norm_lt_one 4 h).mul_left
    (π * ((q:ℝ)+1)^4 * 27 * 4^q)
  refine Summable.of_norm_bounded_eventually u ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop 0] with m e
  have a : (1:ℝ) ≤ m := by exact_mod_cast e
  have b : (q:ℝ)+m ≤ ((q:ℝ)+1)*m := by
    rw [add_mul,one_mul]
    exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) a) le_rfl
  have l : (2:ℝ)*((q:ℝ)+m)+1 ≤ 3*(((q:ℝ)+1)*m) := by linarith [Nat.cast_nonneg (α:=ℝ) q]
  rw [allowance,length,cost,Nat.sub_add_cancel (by omega : 0<q+m),Real.norm_of_nonneg
    (by positivity)]
  push_cast
  calc
    _ ≤ ‖speed q z‖^m * (π * (3*(((q:ℝ)+1)*m))^3 *
        ((((q:ℝ)+1)*m) * 4^(q+m))) := by gcongr
    _ = _ := by rw [pow_add]; ring

public lemma length_bound' (j : ℕ) : (length j:ℝ) ≤ (length j:ℝ)^3 :=
  le_self_pow₀ (by exact_mod_cast (show 1 ≤ length j by unfold length; omega)) (by decide)

@[expose] public def pairTerm (q : ℕ) (z : ℂ) (m n : ℕ) :=
  speed q z^m * channelAt q n (·^(q+m-1))

public theorem absolutely (t : Wide q z) : Summable (uncurry (pairTerm q z)) := by
  apply Summable.of_norm
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  have b (m n : ℕ) : ‖uncurry (pairTerm q z) (m,n)‖ =
      ‖speed q z‖^m * ‖channelAt q n (·^(q+m-1))‖ := by rw [uncurry_apply_pair,pairTerm,
        norm_mul,norm_pow]
  constructor
  · intro m
    simp only [b]
    exact (channel_summable t.1 _).norm.mul_left _
  simp only [b,tsum_mul_left]
  exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity)
    (tsum_nonneg fun _ ↦ norm_nonneg _)) (fun _ ↦ mul_le_mul_of_nonneg_left
      (channel_sum_bound t.1 _) (by positivity)) (allowance_sum t)

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
