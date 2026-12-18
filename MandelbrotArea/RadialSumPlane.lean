module

public import MandelbrotArea.RadialSumHigher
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
/-!
# A two-dimensional estimate for the absolute Taylor interactions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

public lemma factor_quarter : factor < 1/4 := by
  have e : apery ≤ (π^2/6+1)/2 := by
    apply hasSum_le _ third_value ((hasSum_zeta_two.add (hasSum_ite_eq (1:ℕ) (1:ℝ))).div_const 2)
    intro m
    rcases m.eq_zero_or_pos with rfl|h
    · norm_num
    rcases eq_or_lt_of_le (show 1 ≤ m from h) with rfl|h
    · norm_num
    rw [ite_eq_right h.ne',add_zero]
    have a : 2 ≤ (m:ℝ) := by exact_mod_cast h
    field_simp
    exact a
  have f : 27/25 < fourth := by
    rw [fourth]
    linarith [pow_lt_pow_left₀ Real.pi_gt_d2 (by norm_num) (by decide : 4 ≠ 0)]
  rw [factor,div_lt_iff₀ positive]
  linarith [pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide : 2 ≠ 0)]

@[expose] public def direction (z : ℂ) := z^2 / (‖z‖:ℂ)

public lemma direction_mul (z w : ℂ) :
    direction z * conj (direction w) = direction (z * conj w) := by
  simp only [direction,norm_mul,Complex.norm_conj,map_div₀,map_pow,
    Complex.conj_ofReal,Complex.ofReal_mul,mul_pow,div_mul_div_comm]

public lemma direction_re (z : ℂ) :
    ‖z‖ + (direction z).re ≤ 2*|z.re| := by
  by_cases p : z = 0
  · simp [p,direction]
  have h := norm_pos_iff.mpr p
  rw [direction,Complex.div_ofReal_re,pow_two,Complex.mul_re]
  have j := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (abs_nonneg z.re)
  rw [← pow_two,sq_abs] at j
  have u := Complex.sq_norm z
  rw [Complex.normSq_apply] at u
  field_simp
  linarith

public theorem plane_bound (a : ℕ → ℂ) (I : Finset ℕ) :
    (∑ i ∈ I, ‖a i‖)^2 ≤ 2 * ∑ i ∈ I, ∑ j ∈ I, |(a i*conj (a j)).re| := by
  have e : (∑ i ∈ I, ‖a i‖)^2 + ‖∑ i ∈ I, direction (a i)‖^2 ≤
      2 * ∑ i ∈ I, ∑ j ∈ I, |(a i*conj (a j)).re| := by
    have j (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
      rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
    rw [j,pow_two,map_sum,Finset.sum_mul_sum,Finset.sum_mul_sum]
    simp_rw [Complex.re_sum,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    simpa only [direction_mul,norm_mul,Complex.norm_conj] using direction_re (a i*conj (a k))
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans e

end Affine

end
end MandelbrotArea.Periods.RadialSum
