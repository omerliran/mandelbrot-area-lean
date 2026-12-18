module

public import MandelbrotArea.RadialSumCutSwap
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
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# A truncated reciprocal as the Cauchy potential of a disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cut

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ} {r s M : ℝ}

public lemma inside_average (h : ‖c‖ < ‖z‖) :
    circleAverage (fun w ↦ w*(w*z-c)⁻¹) 0 1 = z⁻¹ := by
  have d := (norm_nonneg _).trans_lt h
  have e : c/z ∈ ball (0:ℂ) |(1:ℝ)| := by
    rw [mem_ball_zero_iff,abs_one,norm_div,div_lt_one d]
    exact h
  have b : DiffContOnCl ℂ (fun _ : ℂ ↦ z⁻¹) (ball 0 |(1:ℝ)|) :=
    (differentiable_const _).differentiableOn.diffContOnCl
  refine Eq.trans (Real.circleAverage_congr_sphere ?_) (b.circleAverage_smul_div e)
  intro w _
  have i : w*z-c = (w-c/z)*z := by rw [sub_mul,div_mul_cancel₀ _ (norm_pos_iff.mp d)]
  simp only [smul_eq_mul,sub_zero,i,mul_inv,div_eq_mul_inv,mul_assoc]

public lemma outside_average (h : ‖z‖ < ‖c‖) :
    circleAverage (fun w ↦ w*(w*z-c)⁻¹) 0 1 = 0 := by
  have a : AnalyticOnNhd ℂ (fun w ↦ w*(w*z-c)⁻¹) (closedBall (0:ℂ) 1) := by
    intro w e
    have i : w*z-c ≠ 0 := by
      have u : ‖w*z‖ < ‖c‖ := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp e)).trans_lt h
      exact sub_ne_zero.mpr (fun b ↦ by rw [b] at u; exact u.false)
    exact analyticAt_id.fun_mul
      (((analyticAt_id.fun_mul analyticAt_const).fun_sub analyticAt_const).fun_inv i)
  have y := a.differentiableOn.diffContOnCl_ball (R:=|(1:ℝ)|) (by rw [abs_one])
  simpa using y.circleAverage

public lemma rotational_average (h : ‖c‖ ≠ ‖z‖) :
    circleAverage (fun w ↦ w*(w*z-c)⁻¹) 0 1 =
      (ball (0:ℂ) ‖z‖).indicator (fun _ ↦ z⁻¹) c := by
  rcases h.lt_or_gt with e|e
  · rw [inside_average e,Set.indicator_of_mem (mem_ball_zero_iff.mpr e)]
  rw [outside_average e,Set.indicator_of_notMem (mt mem_ball_zero_iff.mp e.not_gt)]

public lemma off_sphere (z : ℂ) : ∀ᵐ c : ℂ, ‖c‖ ≠ ‖z‖ := by
  rw [ae_iff]
  refine measure_mono_null (fun c h ↦ mem_sphere_zero_iff_norm.mpr (not_not.mp h))
    (volume.addHaar_sphere 0 ‖z‖)

public lemma ball_inter (r s : ℝ) :
    ball (0:ℂ) r ∩ ball 0 s = ball 0 (min r s) := by
  ext w
  simp [lt_min_iff]

public lemma ball_real (h : 0 ≤ r) : volume.real (ball (0:ℂ) r) = π*r^2 := by
  rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal h,mul_comm]
  rfl

@[expose] public def potential (r : ℝ) (z : ℂ) :=
  (π:ℂ) * (↑(min r ‖z‖):ℂ)^2 * z⁻¹

public theorem integral_potential (h : 0 ≤ r) (z : ℂ) :
    (∫ c in ball 0 r, (z-c)⁻¹) = potential r z := by
  have y := Cut.swap (f:=fun w ↦ w) (g:=fun w ↦ w*z) r
    continuousOn_id (continuousOn_id.mul continuousOn_const)
  have e : (∫ c in ball 0 r, (z-c)⁻¹) =
      ∫ c in ball 0 r, (ball (0:ℂ) ‖z‖).indicator (fun _ ↦ z⁻¹) c := by
    refine Eq.trans ?_ (y.trans ?_)
    · refine Eq.trans (Real.circleAverage_const _ 0 1).symm
        (Real.circleAverage_congr_sphere fun w a ↦ ?_)
      exact (spin r (by simpa using a) z).symm
    exact integral_congr_ae ((ae_restrict_of_ae (off_sphere z)).mono
      (fun _ a ↦ rotational_average a))
  rw [e,setIntegral_indicator measurableSet_ball,ball_inter,setIntegral_const,
    ball_real (le_min h (norm_nonneg _)),Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_pow,potential]

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
