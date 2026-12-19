module

public import MandelbrotArea.RadialSumWeightedSelected
public import MandelbrotArea.RadialSumCandidateGridFastPackets
public import MandelbrotArea.RadialSumCandidateOddPositive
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
# Four exact period selections give lower bounds for the dyadic area sums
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
namespace Band
open Candidate.Parity Candidate.Grid

/-- The four estimates used in the comparison. They will be obtained
from disjoint packets and do not assume an upper bound on any area. -/
public structure Estimates : Prop where
  odd : 0.08345555994902467 < oddPart
  twice : 0.21146008429388086 < masses 1 0
  fourth : 0.02678389078709723 < masses 2 0
  eight : 0.00660000103417140 < masses 3 1

@[expose] public def Row (s : ℕ → Bool) (t : ℕ) : Prop :=
  ∃ S : Finset ↑components, (∀ U ∈ S, s (period U) = true) ∧
    2 * Candidate.Grid.mass t ≤ ∑ U ∈ S, volume.real U.val

public theorem certify (a : Row Blocks.oddFromFive 4283359555)
    (b : Row Blocks.once 2404917682) (c : Row Blocks.Fast.fourth 4262788614)
    (d : Row Blocks.eight 1050422789) : Estimates := by
  constructor
  · obtain ⟨S,h,p⟩ := a
    have m := partial_odd (S:=S) (fun U u ↦ by
      simpa only [Chosen,Blocks.oddFromFive,decide_eq_true_eq] using h U u)
    rw [Candidate.Grid.mass,H] at p
    push_cast at p
    linarith only [p,m,Candidate.Cubic.bounds.1,Real.pi_gt_d20]
  · obtain ⟨S,h,p⟩ := b
    have m := twice_lower (S:=S) (fun U u ↦ by
      simpa only [Blocks.once,decide_eq_true_eq] using h U u)
    rw [Candidate.Grid.mass,H] at p
    push_cast at p
    linarith only [m,p,Real.pi_gt_d20]
  · obtain ⟨S,h,p⟩ := c
    have e : ∀ U ∈ S, 1 < period U ∧ factor 2 (padicValNat 2 (period U)) 0 = 1 := by
      intro U v
      have k := h U v
      simp only [Blocks.Fast.fourth,decide_eq_true_eq] at k
      have g := padicValNat_dvd_iff_le (p:=2) (n:=2) (period_pos U).ne'
      have l := padicValNat_dvd_iff_le (p:=2) (n:=3) (period_pos U).ne'
      have j := period_pos U
      rw [factor_zero]
      norm_num at g l
      exact ⟨by omega,ite_eq_left (by omega)⟩
    have m := lower le_rfl zero_le_one e
    rw [Candidate.Grid.mass,H] at p
    push_cast at p
    linarith only [m,p,Real.pi_gt_d20]
  · obtain ⟨S,h,p⟩ := d
    have m := eight_lower h
    rw [Candidate.Grid.mass,H] at p
    push_cast at p
    linarith only [m,p,Real.pi_gt_d20]

public theorem account :
    oddPart + masses 1 0 + masses 2 0 + masses 3 1 =
      volume.real attracting - 3*π/8 := by
  have a := areas_step zero_le_one (le_refl 1) 0
  have b := areas_step zero_le_one (le_refl 1) 1
  have c := areas_step zero_le_one (le_refl 1) 2
  rw [total,odd_areas] at a
  linarith only [a,b,c]

public theorem Estimates.area (h : Estimates) : 1.50639678116034 < volume.real attracting := by
  linarith only [account,h.odd,h.twice,h.fourth,h.eight,Real.pi_gt_d20]

end Band

end Weighted

end
end MandelbrotArea.Periods.RadialSum
