module

public import MandelbrotArea.RadialSumCandidateGridSorted
public import MandelbrotArea.RadialSumCandidateGridSample
public import MandelbrotArea.RadialSumCandidateOddSplit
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
# A certified obstruction to an aggregate odd-order explanation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Parity

open MandelbrotArea.Periods.RadialSum.Affine

open scoped Classical

public lemma rest_at (h : 1 < period U) (b : ¬ 2 ∣ period U) :
    keep rest U = volume.real U.val := by
  rw [keep,ite_eq_right b,rest,ite_eq_right (mt only_first.mpr h.ne')]

public theorem partial_odd {S : Finset ↑components} (h : ∀ U ∈ S, Grid.Chosen U) :
    Periods.area 3 + (∑ U ∈ S, volume.real U.val) ≤ oddPart := by
  have d : Disjoint (Collar.block 3) S := by
    apply Finset.disjoint_left.mpr
    intro U e v
    have u := (h U v).1
    rw [Collar.mem_block.mp e] at u
    omega
  have e (U : ↑components) (u : U ∈ Collar.block 3 ∪ S) : keep rest U = volume.real U.val := by
    rcases Finset.mem_union.mp u with w|w
    · exact rest_at (by rw [Collar.mem_block.mp w]; decide)
        (by rw [Collar.mem_block.mp w]; decide)
    · exact rest_at (lt_of_lt_of_le (by decide : 1 < 5) (h U w).1) (h U w).2
  rw [Collar.area_block,← Finset.sum_union d,← Finset.sum_congr rfl e]
  exact odd_rest.summable.sum_le_tsum _ fun U _ ↦ part_nonneg U

public theorem odd_lower : 0.08236713946622 < oddPart := by
  obtain ⟨S,p,l⟩ := Grid.collect Grid.Sample.certificate.1
  rw [Grid.Sample.certificate.2,Grid.mass,Grid.H] at l
  push_cast at l
  have e := partial_odd (S:=S) (fun U u ↦ (p U u).1)
  linarith only [e,l,Cubic.bounds.1,Real.pi_gt_d20]

public theorem odd_base_bounds :
    0.02552523492735 < oddBase ∧ oddBase < 0.02552523492736 := by
  have h := Affine.positive
  unfold oddBase
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith [apery_bounds.1,apery_bounds.2,fourth_bounds.1,fourth_bounds.2]

public theorem odd_gap : -0.00083613361127 < oddSum := by
  have a : 0 < 1-oddWeight := by linarith [odd_weight_bounds.2]
  have b := mul_lt_mul_of_pos_left odd_lower a
  have t : 0 < oddBase := by linarith [odd_base_bounds.1]
  have c := mul_le_mul Real.pi_lt_d20.le odd_base_bounds.2.le t.le (by norm_num)
  rw [oddSum]
  linarith [odd_weight_bounds.2]

public theorem odd_excess : 0.00025848003687 < oddSum-oddTarget := by
  linarith [odd_gap,odd_target_bounds.2]

/-- Any match to the statistical window forces a strictly negative
aggregate even contribution. The window itself is an assumption. -/
public theorem even_if_fits (h : Fits (volume.real attracting)) :
    (∑' n, if 2 ∣ n then Affine.balance n else 0) < -0.00025847357872 := by
  rw [even_balances.tsum_eq]
  linarith [odd_gap,(correction_bounds h).1]

public theorem even_if_odd
    (h : (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = oddRadial) :
    (∑' n, if 2 ∣ n then Affine.balance n else 0) < -0.00025848003687 := by
  rw [even_balances.tsum_eq,(Parity.criterion.mp h).tsum_eq]
  linarith [odd_excess]

public theorem even_if_shift
    (h : (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = radial) :
    (∑' n, if 2 ∣ n then Affine.balance n else 0) < -0.00025847988371 := by
  rw [even_balances.tsum_eq,(Candidate.criterion.mp h).tsum_eq]
  linarith [odd_gap,target_bounds.2]

/-- Cancellation *within* the odd periods alone is quantitatively impossible. -/
public theorem discrepancy_odd :
    0.00025848003687 < ∑' n, if 2 ∣ n then 0 else discrepancy n := by
  have p := profile_total (by decide : 1<2) 105
  rw [excluded_two] at p
  push_cast at p
  have q : HasSum (fun n ↦ if 2 ∣ n then 0 else discrepancy n) (oddSum-oddTarget) := by
    refine (odd_balances.sub p).congr_fun fun n ↦ ?_
    by_cases h : 2 ∣ n
    · have z : profile 2 105 n = 0 := by
        rw [profile,ite_eq_right (fun e ↦ e.2 h)]
      rw [ite_eq_left h,ite_eq_left h,z,sub_zero]
    · rw [ite_eq_right h,ite_eq_right h,discrepancy]
  rw [q.tsum_eq]
  exact odd_excess

public theorem no_odd_sum :
    ¬HasSum (fun n ↦ if 2 ∣ n then 0 else Affine.balance n) oddTarget := by
  intro h
  have a := odd_balances.unique h
  linarith [odd_excess]

end Candidate.Parity

end
end MandelbrotArea.Periods.RadialSum
