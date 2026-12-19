module

public import MandelbrotArea.RadialSumWeightedEndpoints
public import MandelbrotArea.RadialSumCandidateGridFilteredTotal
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
# Area of periods twice odd and divisible by eight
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
open Candidate.Grid

public theorem lower {S : Finset ↑components} (a : 0 ≤ t) (b : t ≤ 1)
    (s : ∀ U ∈ S, 1 < period U ∧ factor k (padicValNat 2 (period U)) t = 1) :
    (∑ U ∈ S, volume.real U.val) ≤ masses k t := by
  have m := tail_sum rest_total.summable a b (fun U ↦ padicValNat 2 (period U)) k
  refine le_trans (Finset.sum_le_sum ?_) (m.summable.sum_le_tsum S ?_ |>.trans_eq m.tsum_eq)
  · intro U u
    obtain ⟨h,j⟩ := s U u
    simp only [j,one_mul,rest,ite_eq_right (mt only_first.mpr h.ne'),le_refl]
  intro U _
  exact mul_nonneg (by unfold factor;split <;> positivity) (rest_ge U)

public theorem twice_lower {S : Finset ↑components}
    (d : ∀ U ∈ S, 2 < period U ∧ 2 ∣ period U ∧ ¬ 4 ∣ period U) :
    π / 16 + (∑ U ∈ S, volume.real U.val) ≤ masses 1 0 := by
  have u : Disjoint (Collar.block 2) S := Finset.disjoint_left.mpr fun U i j ↦
    (d U j).1.ne (Collar.mem_block.mp i).symm
  have e : ∀ U ∈ Collar.block 2 ∪ S, 1 < period U ∧
      factor 1 (padicValNat 2 (period U)) 0 = 1 := by
    intro U f
    rw [factor_zero]
    rcases Finset.mem_union.mp f with y|y
    · rw [Collar.mem_block.mp y,padicValNat.self (by decide)]
      norm_num
    have q := d U y
    have g := padicValNat_dvd_iff_le (p:=2) (n:=1) (period_pos U).ne'
    have l := padicValNat_dvd_iff_le (p:=2) (n:=2) (period_pos U).ne'
    norm_num at g l
    exact ⟨by omega,ite_eq_left (by omega)⟩
  have w := lower le_rfl zero_le_one e
  rw [Finset.sum_union u,← Collar.area_block,Periods.area,layer_two,Interior.bulb_area] at w
  exact w

public theorem eight_lower {S : Finset ↑components}
    (h : ∀ U ∈ S, Blocks.eight (period U) = true) :
    (∑ U ∈ S, volume.real U.val) ≤ masses 3 1 := by
  have e : ∀ U ∈ S, 1 < period U ∧ factor 3 (padicValNat 2 (period U)) 1 = 1 := by
    intro U u
    have d : 2^3 ∣ period U := by
      rw [show (2:ℕ)^3 = 8 by decide]
      simpa only [Blocks.eight,decide_eq_true_eq] using h U u
    have m := (padicValNat_dvd_iff_le (period_pos U).ne').mp d
    exact ⟨lt_of_lt_of_le (by decide : 1 < 2^3) (Nat.le_of_dvd (period_pos U) d),
      by rw [factor,ite_eq_left m,one_pow]⟩
  exact lower zero_le_one le_rfl e

public theorem twice_area : 0.21111361733577 < masses 1 0 := by
  obtain ⟨_,S,h,p⟩ := Blocks.twice_packet
  have d : ∀ U ∈ S, 2 < period U ∧ 2 ∣ period U ∧ ¬ 4 ∣ period U := by
    intro U e
    simpa only [Blocks.once,decide_eq_true_eq] using (h U e).1
  have w := twice_lower d
  rw [mass,H] at p
  push_cast at p
  linarith only [w,p,Real.pi_gt_d20]

public theorem eight_area : 0.00634990566027 < masses 3 1 := by
  obtain ⟨_,S,h,p⟩ := Blocks.eight_packet
  have w := eight_lower (fun U u ↦ (h U u).1)
  rw [mass,H] at p
  push_cast at p
  linarith only [w,p,Real.pi_gt_d20]

public theorem total : masses 0 1 = volume.real attracting-3*π/8 := by
  rw [masses_zero,outside,amount,← rest_total.tsum_eq]
  simp only [row,tune,one_pow,one_mul]

end Weighted

end
end MandelbrotArea.Periods.RadialSum
