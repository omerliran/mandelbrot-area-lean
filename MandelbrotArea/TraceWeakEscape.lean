module

public import MandelbrotArea.TraceWeakGreen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Ray.Multibrot.Potential
import Ray.Multibrot.Basic
import Ray.Dynamics.Potential
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Normalization at a moving point escaping to infinity
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Weak
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

public lemma offset (z y : ℂ) : |dist z y - ‖y‖| ≤ ‖z‖ := by
  rw [dist_comm,dist_eq_norm]
  simpa only [sub_right_comm y z y,sub_self,zero_sub,norm_neg] using
    abs_norm_sub_norm_le (y-z) y

public theorem approach {Y : ℕ → ℂ} (u : Tendsto (fun n ↦ ‖Y n‖) atTop atTop)
    (c z : ℂ) (h : ℕ) :
    Tendsto (fun n ↦ max (radius h) (dist z (Y n)) * Julia.value c (Y n)) atTop (𝓝 1) := by
  have A : Tendsto (fun n ↦ ‖Y n‖ * Julia.value c (Y n)) atTop (𝓝 1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have t := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.864)).comp u).const_mul 0.8095
    rw [mul_zero] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
      (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
    filter_upwards [u.eventually (eventually_ge_atTop 4),
      u.eventually (eventually_ge_atTop ‖c‖)] with n p q
    rw [Real.dist_eq]
    exact asymptotic p q
  have B : Tendsto (fun n ↦ dist z (Y n) / ‖Y n‖) atTop (𝓝 1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have t := (tendsto_inv_atTop_zero.comp u).const_mul ‖z‖
    rw [mul_zero] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
      (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
    filter_upwards [u.eventually (eventually_gt_atTop 0)] with n p
    rw [Real.dist_eq,div_sub_one p.ne',abs_div,abs_of_pos p,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (offset z _) (inv_nonneg.mpr p.le)
  have AB := B.mul A
  rw [one_mul] at AB
  apply AB.congr'
  filter_upwards [u.eventually (eventually_gt_atTop (‖z‖+1))] with n p
  have j := (abs_le.mp (offset z (Y n))).1
  rw [max_eq_right (show radius h ≤ dist z (Y n) by linarith only [j,p,unit h])]
  have e : 0 < ‖Y n‖ := by linarith [norm_nonneg z]
  field_simp
end Weak
end Tube

end
end MandelbrotArea.Periods.Backward
