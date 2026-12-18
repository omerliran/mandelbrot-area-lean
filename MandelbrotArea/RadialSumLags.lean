module

public import MandelbrotArea.RadialSumPairEnergy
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
# Exact lag expansion of the unweighted sum and explicit uniform error in the lag index
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine.Flow

open Lauricella
open scoped Classical

public theorem impulse_support (i : ℕ) : impulse (first,i) = 0 := by
  have e : (first,i) ∉ range child := by
    rintro ⟨⟨⟨V,k⟩,w⟩,t⟩
    exact first_not_target ⟨(V,w),congrArg Prod.fst t⟩
  change data (first,i) - spread data (first,i) = 0
  rw [spread_zero _ _ e,sub_zero]
  simp [data]

public lemma support (n : ℕ) (h : period U < 2^(n+1)) (i : ℕ) :
    shift^[n] impulse (U,i) = 0 := by
  induction n generalizing U with
  | zero =>
    have p := period_pos U
    norm_num at h
    rw [only_first.mp (show period U = 1 by omega)]
    exact impulse_support i
  | succ n ih =>
    rw [iterate_succ_apply']
    change spread (shift^[n] impulse) (U,i) = 0
    by_cases e : U ∈ range target
    · obtain ⟨⟨V,w⟩,rfl⟩ := e
      have r : period V < 2^(n+1) := by
        obtain ⟨_,v⟩ := contact V w
        rw [v.periods,pow_succ _ (n+1)] at h
        exact lt_of_not_ge fun p ↦ h.not_ge (Nat.mul_le_mul p w.property)
      change spread _ (child ((V,i),w)) = _
      rw [spread_edge,ih r,mul_zero]
    apply spread_zero
    rintro ⟨⟨⟨V,k⟩,w⟩,t⟩
    exact e ⟨(V,w),congrArg Prod.fst t⟩

public lemma interaction_zero (n : ℕ) (h : period U < 2^(n+1)) : interaction n U = 0 := by
  simp [interaction,pairing,support n h]

public theorem period_formula (n p : ℕ) :
    ∃ E : Formula, E.eval = ((∑ U ∈ Collar.block p, interaction n U : ℝ) : ℂ) := by
  apply finite_formula
  rw [Complex.ofReal_sum]
  exact constants.sum_mem fun U _ ↦ represented_impulse.pair (represented_impulse.iterate n) U

@[expose] public def lag (n : ℕ) := ∑' U, interaction n U

public theorem lag_zero : lag 0 = ‖impulse‖^2 := by
  rw [lag,(interaction_row 0).tsum_eq,iterate_zero_apply,real_inner_self_eq_norm_sq]

public theorem lag_succ (n : ℕ) : lag (n+1) = correlation impulse n :=
  (interaction_row _).tsum_eq

public theorem lag_bound (n : ℕ) : ‖lag n‖ ≤ 45*π/32 * ratio^n := by
  have v : ‖impulse‖^2 ≤ 45*π/32 := by
    linarith only [norm_limit,pow_le_pow_left₀ (norm_nonneg _) impulse_bound 2]
  have r := mul_le_mul_of_nonneg_right v (pow_nonneg ratio_nonneg n)
  rw [lag]
  have a := ((interaction_row n).summable.norm.hasSum)
  refine le_trans (HasSum.norm_le_of_bounded ((interaction_row n).summable.hasSum)
    a (fun _ ↦ le_rfl)) ((interaction_bound_row n).trans ?_)
  rwa [mul_comm]

public theorem lag_area :
    volume.real attracting =
      3*π/8 + (lag 0 + 2*∑' n : ℕ, lag (n+1))/(1-factor) := by
  simp_rw [lag_zero,lag_succ]
  have b : (1-factor)*(volume.real attracting - 3*π/8) =
      ‖impulse‖^2 + 2*∑' n, correlation impulse n := by
    rw [← charts_norm,Flow.potential]
    rfl
  rw [← b,mul_div_cancel_left₀ _ (sub_pos.mpr factor_lt_one).ne',add_sub_cancel]

public theorem lag_unweighted :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * ((3*π/8 + (lag 0 + 2*∑' n : ℕ, lag (n+1))/(1-factor) : ℝ) : ℂ) := by
  have e := moment_zero
  simp only [moment,pow_zero,one_mul] at e
  rw [e,lag_area]

public theorem lag_approximation (n : ℕ) :
    ‖volume.real attracting -
      (3*π/8 + (lag 0 + 2*∑ i ∈ Finset.range n, lag (i+1))/(1-factor))‖ ≤
      5*π/2 * ratio^(n+1) := by
  have e : approximation n =
      3*π/8 + (lag 0 + 2*∑ i ∈ Finset.range n, lag (i+1))/(1-factor) := by
    simp_rw [approximation,firstLags,constant_eq,local_eq,lag_zero,lag_succ]
    ring
  rw [← e]
  exact approximate n

end Affine.Flow

end
end MandelbrotArea.Periods.RadialSum
