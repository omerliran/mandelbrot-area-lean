module

public import MandelbrotArea.RadialSumWeightedBandDenominator
public import MandelbrotArea.RadialSumCandidateGridBandOddEarly
public import MandelbrotArea.RadialSumCandidateGridBandTwiceEarly
public import MandelbrotArea.RadialSumCandidateGridBandFourthEarly
public import MandelbrotArea.RadialSumCandidateGridBandEightEarly
public import MandelbrotArea.RadialSumCandidateGridBandOddLater
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater
public import MandelbrotArea.RadialSumCandidateGridBandFourthLater
public import MandelbrotArea.RadialSumCandidateGridBandEightLater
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
# Exact tests on the periods divisible by four and by eight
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
open Candidate.Grid.Blocks.Fast

public theorem verified : Estimates := by
  apply certify
  · exact unite OddEarly.proof OddLater.proof
  · exact unite TwiceEarly.proof TwiceLater.proof
  · exact unite FourthEarly.proof FourthLater.proof
  · exact unite EightEarly.proof EightLater.proof

public theorem attracting_floor : 1.50639678116034 < volume.real attracting :=
  verified.area

public theorem positive_before_four :
    0.00000846140090 < ∑' n : ℕ, if ¬ 4 ∣ n then Affine.balance n else 0 := by
  rw [first_pair.tsum_eq]
  exact verified.low

public theorem negative_once (v : volume.real attracting ≤ 1.5065918956) :
    (∑' n : ℕ, if 2 ∣ n ∧ ¬ 4 ∣ n then Affine.balance n else 0) < -0.00001602963815 := by
  have h := (layer 1).tsum_eq
  rw [pow_one,show (2:ℕ)^(1+1) = 4 by decide] at h
  rw [h]
  exact verified.one v

public theorem negative_four (v : volume.real attracting ≤ 1.5065918956) :
    (∑' n : ℕ, if 4 ∣ n ∧ ¬ 8 ∣ n then Affine.balance n else 0) < -0.00110444288953 :=
  exact_band.trans_lt (verified.two v)

public theorem positive_eight (v : volume.real attracting ≤ 1.5065918956) :
    0.00000137429675 < ∑' n : ℕ, if 8 ∣ n then Affine.balance n else 0 := by
  have d := (divisible 3).tsum_eq
  rw [show (2:ℕ)^3 = 8 by decide] at d
  rw [d]
  exact verified.three v

public theorem positive_remainder (v : volume.real attracting ≤ 1.5065918956) :
    0.00000983569765 < ∑' n : ℕ, if n % 8 ≠ 4 then Affine.balance n else 0 :=
  verified.outside v

public theorem both_proposals
    (h : (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) ∈
      ({Candidate.radial,Candidate.Parity.oddRadial} : Set ℂ)) :
    pieces 1 0 < -0.00001602963815 ∧ pieces 2 0 < -0.00110444288953 ∧
      0.00000137429675 < pieces 3 1 ∧
      0.00000983569765 < (∑' n : ℕ, if n % 8 ≠ 4 then Affine.balance n else 0) := by
  have v := (trial_window h).2
  exact ⟨verified.one v,verified.two v,verified.three v,verified.outside v⟩

public theorem obstruction (v : volume.real attracting ≤ 1.5065918956) :
    5*|pieces 1 0| < |pieces 2 0| ∧ |pieces 0 0|+3*|pieces 1 0| < |pieces 2 0| :=
  verified.dominates v

public theorem no_short_denominator (v : volume.real attracting ≤ 1.5065918956)
    {q₁ q₂ : ℝ} {G : ℝ → ℝ} (a : |q₁| ≤ 3) (b : |q₂| ≤ 1)
    (c : ContinuousOn G (Icc 0 1)) :
    ¬ ∀ t ∈ Icc (0:ℝ) 1, (1+t*(q₁+t*(q₂+t*G t)))*change t = α+t*β :=
  verified.no_affine_numerator v a b c

public theorem no_two_ratios (v : volume.real attracting ≤ 1.5065918956)
    {s t : ℝ} (a : |s| ≤ 1) (b : |t| ≤ 1) :
    ¬ ∀ r ∈ Icc (0:ℝ) 1, (1-s*r)*(1-t*r)*change r = α+r*β := by
  intro g
  have z : |-(s+t)| ≤ 3 := by rw [abs_neg]; linarith only [abs_add_le s t,a,b]
  have u : |s*t| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) b).trans a
  apply no_short_denominator (α:=α) (β:=β) (G:=fun _ ↦ 0) v z u continuousOn_const
  intro r H
  rw [← g r H]
  ring

end Band

end Weighted

end
end MandelbrotArea.Periods.RadialSum
