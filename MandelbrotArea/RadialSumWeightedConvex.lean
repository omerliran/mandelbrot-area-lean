module

public import MandelbrotArea.RadialSumWeightedModels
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
# A strict secant bound from all periods divisible by eight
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
private lemma power_bound (a : 0 ≤ s) (b : s ≤ t) (d : t ≤ 1) (j : ℕ) :
    (1-s)*t^(j+2)+(t-s)*(1-t)*(1-s) ≤ (1-t)*s^(j+2)+(t-s) := by
  induction j with
  | zero =>
    simp only [zero_add]
    exact le_of_eq (by ring)
  | succ j ih =>
    have u := mul_nonneg (mul_nonneg (sub_nonneg.mpr (b.trans d)) (sub_nonneg.mpr d))
      (sub_nonneg.mpr (pow_le_pow_left₀ a b (j+2)))
    rw [show j.succ+2 = j+2+1 by omega,pow_succ t (j+2),pow_succ s (j+2)]
    linarith only [u,ih]

private lemma one_bound (a : 0 ≤ s) (b : s ≤ t) (d : t ≤ 1) (j : ℕ) :
    (1-s)*factor 1 j t + (t-s)*(1-t)*(1-s)*factor 3 j 1 ≤
      (1-t)*factor 1 j s + (t-s)*factor 1 j 1 := by
  by_cases i : 3 ≤ j
  · have l : 1 ≤ j := by omega
    simp only [factor,i,l,ite_true,one_pow,mul_one]
    rw [show j-1 = (j-3)+2 by omega]
    exact power_bound a b d _
  interval_cases j <;> norm_num [factor]
  linarith

public theorem strict_secant (a : 0 ≤ s) (b : s ≤ t) (d : t ≤ 1) :
    (1-s)*masses 1 t + (t-s)*(1-t)*(1-s)*masses 3 1 ≤
      (1-t)*masses 1 s + (t-s)*masses 1 1 := by
  let N := fun U : ↑components ↦ padicValNat 2 (period U)
  have i := tail_sum rest_total.summable (a.trans b) d N 1
  have j := tail_sum rest_total.summable a (b.trans d) N 1
  have k := tail_sum rest_total.summable zero_le_one (le_refl 1) N
  refine hasSum_le (fun U ↦ ?_) ((i.mul_left (1-s)).add ((k 3).mul_left ((t-s)*(1-t)*(1-s))))
    ((j.mul_left (1-t)).add ((k 1).mul_left (t-s)))
  simp only [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (one_bound a b d _) (rest_ge U)

public theorem reciprocal_secant (a : 0 < s) (b : s ≤ t) (d : t ≤ 1) (f : 0 ≤ α) :
    (1-s)*(α/t) ≤ (1-t)*(α/s)+(t-s)*α := by
  have v := a.trans_le b
  field_simp
  have g := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr d))
    (sub_nonneg.mpr (b.trans d))) f
  linarith only [g]

end Weighted

end
end MandelbrotArea.Periods.RadialSum
