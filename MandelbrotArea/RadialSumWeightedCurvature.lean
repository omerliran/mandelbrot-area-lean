module

public import MandelbrotArea.RadialSumWeightedReference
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
# Certified curvature of the rational comparison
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
open Candidate Candidate.Parity

public lemma base_excess : 0 < masses 0 0-base := by
  rw [← zero_value,difference le_rfl zero_le_one,start]
  exact mul_pos (div_pos (scale_pos zero_le_one) (gap_pos zero_le_one))
    (lt_trans (by norm_num) odd_positive)

public theorem ratio_bounds : 0 < ratio ∧ ratio < 0.192247 := by
  have h := gap_pos (t:=0) zero_le_one
  rw [ratio,lt_div_iff₀ h,div_lt_iff₀ h,gap,scale,top]
  constructor <;> linarith only [apery_bounds.1,apery_bounds.2,fourth_bounds.1,fourth_bounds.2]

public theorem unit_bounds : 0.0125535 < unitCost ∧ unitCost < 0.0125536 := by
  have h := gap_pos (t:=0) zero_le_one
  rw [unitCost,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity),gap,scale,top]
  constructor <;> linarith only [apery_bounds.1,apery_bounds.2,fourth_bounds.1,fourth_bounds.2,
    Real.pi_gt_d20,Real.pi_lt_d20]

private lemma upper {a b c d : ℝ} (ha : 0 ≤ a) (hx : a ≤ b)
    (hd : 0 ≤ d) (hy : c ≤ d) : a*c ≤ b*d :=
  (mul_le_mul_of_nonneg_left hy ha).trans (mul_le_mul_of_nonneg_right hx hd)

public theorem curve_upper : curve < 0.028138 := by
  have h : 0 ≤ unitCost := by linarith only [unit_bounds.1]
  have p := upper h unit_bounds.2.le (by norm_num : (0:ℝ) ≤ 7*1.202057-8)
    (show 7*apery-8 ≤ 7*1.202057-8 by linarith only [apery_bounds.2])
  have a : base ≤ 0.083236 := by unfold base;linarith only [p]
  have b := upper h unit_bounds.2.le (by norm_num : (0:ℝ) ≤ 24-7*1.2020569)
    (show 24-7*apery ≤ 24-7*1.2020569 by linarith only [apery_bounds.1])
  have c := upper ratio_bounds.1.le ratio_bounds.2.le (by norm_num) a
  have d : linear ≤ 0.211658 := by unfold linear;linarith only [b,c]
  have e := upper ratio_bounds.1.le ratio_bounds.2.le (by norm_num) d
  unfold curve
  linarith only [e,unit_bounds.1]

public theorem curvature_upper : curve*ratio/(1-ratio) < 0.006697 := by
  have b : 0 < 1-ratio := by linarith only [ratio_bounds.2]
  rw [div_lt_iff₀ b]
  have c := upper ratio_bounds.1.le ratio_bounds.2.le (by norm_num) curve_upper.le
  linarith only [c,ratio_bounds.2]

end Weighted

end
end MandelbrotArea.Periods.RadialSum
