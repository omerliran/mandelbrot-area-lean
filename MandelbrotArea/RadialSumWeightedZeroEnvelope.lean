module

public import MandelbrotArea.RadialSumWeightedZeroTransfer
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
# Two-sided moment bounds for signed weights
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
namespace Zeros

/-- Evaluate the certified part against a shifted geometric weight. -/
@[expose] public def model (d t : ℝ) :=
  0.0834555599490*(t^0-d) +
  0.2114600842938*(t^1-d) +
  0.0267838907870*(t^2-d) +
  0.0052726832399*(t^3-d) +
  0.0010692167248*(t^4-d) +
  0.0002102015077*(t^5-d) +
  0.0000399918524*(t^6-d) +
  0.0000067136211*(t^7-d) +
  0.0000011940879*(t^8-d)

public theorem envelope (b : t ∈ Icc (-1 : ℝ) 1) (h : ∀ k : ℕ, 0 ≤ s*(t^k-r)) :
    s*model r t ≤ s*(value X t-r*(volume.real attracting-3*π/8)) := by
  have w : HasSum (fun k ↦ X k*(s*(t^k-r)))
      (s*(value X t-r*(volume.real attracting-3*π/8))) := by
    refine (((expansion areas.summable b).sub (areas.mul_left r)).mul_left s).congr_fun
      fun k ↦ ?_
    ring
  have d := w.summable.sum_le_tsum (Finset.range 9) (fun k _ ↦ mul_nonneg (area_nonneg _) (h k))
  rw [w.tsum_eq] at d
  refine le_trans ?_ d
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,X,model]
  linarith only [
    mul_le_mul_of_nonneg_right layer0.le (h 0),
    mul_le_mul_of_nonneg_right layer1.le (h 1),
    mul_le_mul_of_nonneg_right layer2.le (h 2),
    mul_le_mul_of_nonneg_right layer3.le (h 3),
    mul_le_mul_of_nonneg_right layer4.le (h 4),
    mul_le_mul_of_nonneg_right layer5.le (h 5),
    mul_le_mul_of_nonneg_right layer6.le (h 6),
    mul_le_mul_of_nonneg_right layer7.le (h 7),
    mul_le_mul_of_nonneg_right layer8.le (h 8)]

public theorem high (b : t ∈ Icc (-1 : ℝ) 1) :
    value X t ≤ model 1 t+(volume.real attracting-3*π/8) := by
  have u : |t| ≤ 1 := abs_le.mpr b
  have e := envelope (s:=-1) (r:=1) b (fun k ↦ by
    have a := (le_abs_self (t^k)).trans ((abs_pow t k).le.trans (pow_le_one₀ (abs_nonneg _) u))
    linarith)
  linarith only [e]

public theorem low (b : t ∈ Icc (-1 : ℝ) 1) :
    model (min t 0) t + min t 0*(volume.real attracting-3*π/8) ≤ value X t := by
  have u : |t| ≤ 1 := abs_le.mpr b
  have e := envelope (s:=1) (r:=min t 0) b (fun k ↦ by
    rw [one_mul,sub_nonneg]
    rcases le_total 0 t with a|a
    · exact (min_le_right _ _).trans (pow_nonneg a _)
    rw [min_eq_left a]
    by_cases z : k = 0
    · rw [z,pow_zero]; exact b.2
    have d := (neg_le_abs (t^k)).trans ((abs_pow t k).le.trans
      (pow_le_of_le_one (abs_nonneg _) u z))
    rwa [abs_of_nonpos a,neg_le_neg_iff] at d)
  linarith only [e]

end Zeros

end Weighted

end
end MandelbrotArea.Periods.RadialSum
