module

public import MandelbrotArea.RadialSumQuadraticRemainder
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
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Positivity of the remainder of the parent multiplier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn}

public lemma half_real (a b : ℂ) :
    ((a+b)/(a-b)).re = (‖a‖^2-‖b‖^2)/‖a-b‖^2 := by
  rw [Complex.div_re,← add_div,Complex.normSq_eq_norm_sq,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,← Complex.normSq_eq_norm_sq a,← Complex.normSq_eq_norm_sq b,
    Complex.normSq_apply,Complex.normSq_apply]
  ring

public lemma remainder_formula (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) :
    remainder v R z = (ratio v:ℂ)*((R z+v.val)/(R z-v.val))-(1+z)/(1-z) := by
  have d := sub_smul_dslope R 1 z
  rw [smul_eq_mul,h.attachment] at d
  have r := sub_smul_dslope (dslope R 1) 1 z
  rw [smul_eq_mul,dslope_same,tangent_deriv h] at r
  have a : z-1 ≠ 0 := sub_ne_zero.mpr (fun u ↦ (mem_ball_zero_iff.mp e).ne (by rw [u,norm_one]))
  have b := slope_ne h e
  rw [remainder,show R z = (z-1)*dslope R 1 z+v.val from (eq_sub_iff_add_eq.mp d).symm,
    add_sub_cancel_right,show 1-z = -(z-1) by ring]
  field_simp
  linear_combination 2 * r

public theorem remainder_open (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) : 0 ≤ (remainder v R z).re := by
  have a : 0 < ‖1-z‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
    fun p ↦ (mem_ball_zero_iff.mp e).ne (by rw [← p,norm_one])))
  have b : 0 < ‖R z-v.val‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
    fun p ↦ (h.outside z e).ne (by rw [p,h.unit])))
  have g := mul_le_mul_of_nonneg_left (h.julia e) (ratio_positive v).le
  rw [← norm_neg (z-1),neg_sub] at g
  rw [remainder_formula h e,Complex.sub_re,Complex.re_ofReal_mul,half_real,half_real,
    h.unit,norm_one,one_pow,sub_nonneg,← mul_div_assoc,div_le_div_iff₀ a b]
  linarith only [g,congrArg (fun y ↦ (1-‖z‖^2)*y*‖R z-v.val‖^2) (ratio_inverse v)]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
