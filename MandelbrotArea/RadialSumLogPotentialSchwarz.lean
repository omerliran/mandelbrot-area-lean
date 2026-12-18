module

public import MandelbrotArea.RadialSumLogPotentialTip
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

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Uniform control of the logarithms at exterior test points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Post.Potential

public lemma pick_bound (h : Schur f) (t : w ∈ ball (0:ℂ) 1) :
    ‖f w - f 0‖ ≤ ‖w‖ * ‖1-conj (f 0)*f w‖ := by
  by_cases b : ‖f 0‖ < 1
  · have d := (h.next_schur b).bound _ t
    have e := mul_le_mul_of_nonneg_left d (norm_nonneg w)
    rw [mul_one,← norm_mul,Schur.nextTest] at e
    have r := sub_smul_dslope (Schur.change f) 0 w
    rw [show Schur.change f 0 = 0 by simp [Schur.change],sub_zero,sub_zero,smul_eq_mul] at r
    rw [r] at e
    rw [Schur.change,norm_div,div_le_iff₀ (norm_pos_iff.mpr (h.nonzero b t))] at e
    exact e
  have u := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball _ _).isPreconnected
    isOpen_ball h.diff (mem_ball_self one_pos) (fun y e ↦ (h.bound y e).trans (not_lt.mp b))
  rw [u t,Function.const_apply,sub_self,norm_zero]
  positivity

public lemma ratio_bound (h : Schur f) (b : ‖w‖ ≤ 1/5) :
    2*‖f w-f 0‖ ≤ 1-‖f 0‖ := by
  have v := pick_bound h (mem_ball_zero_iff.mpr (by linarith : ‖w‖ < 1))
  have a := h.bound _ (mem_ball_self one_pos)
  have e := norm_sub_le (1-conj (f 0)*f 0) (conj (f 0)*(f w-f 0))
  rw [show 1-conj (f 0)*f 0-conj (f 0)*(f w-f 0) = 1-conj (f 0)*f w by ring,
    norm_mul (conj (f 0)),Complex.norm_conj,mul_comm (conj (f 0)) (f 0),
    Complex.mul_conj,← Complex.sq_norm,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_of_nonneg (by nlinarith [norm_nonneg (f 0)])] at e
  have l := v.trans ((mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left e (by norm_num)))
  nlinarith [mul_le_mul_of_nonneg_right a (norm_nonneg (f w-f 0)),sq_nonneg (1-‖f 0‖)]

public lemma disk (U : ↑components) : Schur (fun w ↦ extended U w / 2) := by
  constructor
  · exact fun w h ↦ ((analyticChart U (mem_ball_zero_iff.mp h)).differentiableAt.div_const
      _).differentiableWithinAt
  intro w h
  rw [norm_div,Complex.norm_ofNat,div_le_one (by norm_num)]
  exact critical_bound (component_sub U (Spectrum.inside U (mem_ball_zero_iff.mp h))) 0

public theorem exterior_change (u : 2 ≤ ‖z‖) (b : ‖w‖ ≤ 1/5) (U : ↑components) :
    2*‖extended U w - (central U).val‖ ≤ ‖z-(central U).val‖ := by
  have e := ratio_bound (disk U) b
  rw [central_value,← sub_div,norm_div,norm_div,Complex.norm_ofNat] at e
  linarith [norm_sub_norm_le z (central U).val]

public lemma inner_angle (d : 1 < period U) (h : w ∈ zone) : ‖angle U w‖ ≤ 1/5 := by
  rw [angle,norm_pow]
  have p : ‖w / moved U w‖ ≤ 3/8 := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (moved_ne d h))]
    linarith [small_norm h,away d h]
  apply (pow_le_pow_left₀ (norm_nonneg _) p _).trans
  apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/8) (by norm_num)
    (show 2 ≤ period U from d)).trans
  norm_num

end Post.Potential

end LogMean

end
end MandelbrotArea.Periods.RadialSum
