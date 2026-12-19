module

public import MandelbrotArea.RadialSumWeightedCurvature
public import MandelbrotArea.RadialSumWeightedConvex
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
# Secants of the rational comparison between two weights and one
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
@[expose] public def curvature (s t : ℝ) :=
  (curve*ratio/(1-ratio)) / ((1-ratio*s)*(1-ratio*t))

public theorem line_secant (b : s ≤ t) (d : t ≤ 1) :
    (1-s)*line t+(t-s)*(1-t)*(1-s)*curvature s t =
      (1-t)*line s+(t-s)*line 1 := by
  have a := away (b.trans d)
  have k := away d
  have l : 0 < 1-ratio := by linarith [ratio_bounds.2]
  have q (x : ℝ) (e : 0 < 1-ratio*x) :
      (line x-linear)*(1-ratio*x) = curve*x := by
    rw [line,add_sub_cancel_left,div_mul_cancel₀ _ e.ne']
  have w : curvature s t * ((1-ratio*s)*(1-ratio*t))*(1-ratio) = curve*ratio := by
    rw [curvature,div_mul_cancel₀ _ (mul_pos a k).ne',div_mul_cancel₀ _ l.ne']
  apply mul_right_cancel₀ (mul_pos (mul_pos a k) l).ne'
  linear_combination (1-s)*(1-ratio*s)*(1-ratio) * q t k +
    (t-s)*(1-t)*(1-s) * w - (1-t)*(1-ratio*t)*(1-ratio) * q s a -
    (t-s)*(1-ratio*s)*(1-ratio*t) * q 1 (by simpa using l)

public theorem sharp (a : 0 ≤ s) (b : s ≤ t) (d : t ≤ 1) :
    curvature s t ≤ 0.006697 + 0.002*(s+t) := by
  have p := ratio_bounds.1
  have q := ratio_bounds.2
  have A : 0.807 ≤ 1-ratio*s :=
    by linarith only [q,mul_le_of_le_one_right p.le (b.trans d)]
  have B : 0.807 ≤ 1-ratio*t :=
    by linarith only [q,mul_le_of_le_one_right p.le d]
  have u := mul_le_mul A B (by norm_num) (away (b.trans d)).le
  have m : 0 ≤ s+t := add_nonneg a (a.trans b)
  have v := mul_le_mul_of_nonneg_right u m
  have w := mul_le_mul_of_nonneg_right q.le m
  have e := mul_nonneg (mul_nonneg p.le a) (mul_nonneg p.le (a.trans b))
  rw [curvature,div_le_iff₀ (mul_pos (away (b.trans d)) (away d))]
  linarith only [curvature_upper,m,v,w,e]

public theorem peak (a : 0 ≤ s) (b : s ≤ t) (d : t ≤ 1) :
    (1-s)*(1-t)*(s+t) ≤ 8/27 := by
  have u := mul_nonneg (add_nonneg a (a.trans b)) (sq_nonneg (s-t))
  have v := mul_nonneg (sq_nonneg (s+t-2/3)) (show 0 ≤ 8/3-(s+t) by linarith)
  linarith only [u,v]

public theorem margin (a : 0 ≤ s) (b : s ≤ t) (d : t ≤ 1) :
    (1-s)*(1-t)*(curvature s t-masses 3 1) < 0.001 := by
  have f := sub_nonneg.mpr (b.trans d)
  have g := sub_nonneg.mpr d
  have h : (1-s)*(1-t) ≤ 1 :=
    (mul_le_of_le_one_left g (by linarith)).trans (by linarith)
  have i := mul_le_mul_of_nonneg_left (sub_le_sub (sharp a b d) eight_area.le)
    (mul_nonneg f g)
  linarith only [i,h,peak a b d]

end Weighted

end
end MandelbrotArea.Periods.RadialSum
