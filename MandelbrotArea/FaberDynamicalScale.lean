module

public import MandelbrotArea.FaberDynamicalSeries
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

public import Ray.Multibrot.Tail
public import Ray.Koebe.Gronwall
public import Ray.Multibrot.RayBound
public import Ray.Multibrot.Rinv
public import Ray.Dynamics.Postcritical
public import Ray.Multibrot.Postcritical
public import MandelbrotArea.RayMotion

/-!
# Univalence up to the first critical equipotential
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Dynamical

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

@[expose] public def scale (c a z : ℂ) := numerator c (a*z)
@[expose] public def curve (c a z : ℂ) := z*scale c a z⁻¹

public lemma inside (v : a ≠ 0) (h : ‖a‖ ≤ height c) (b : ‖z‖ < 1) :
    ‖a*z‖ < height c := by
  rw [norm_mul]
  exact (mul_lt_of_lt_one_right (norm_pos_iff.mpr v) b).trans_le h

public lemma scale_analytic (v : a ≠ 0) (h : ‖a‖ ≤ height c) :
    AnalyticOnNhd ℂ (scale c a) (ball 0 1) :=
  fun _ e ↦ (analytic (inside v h (mem_ball_zero_iff.mp e))).comp
    (analyticAt_const.mul analyticAt_id)

public lemma scale_coeff (h : ‖a‖ ≤ height c) (j : ℕ) :
    coeff (scale c a) j = a^j * stretch (model c) j := by
  have o : IsOpen (ball (0:ℂ) (height c)) := isOpen_ball
  have m := mem_ball_self (x:=(0:ℂ)) (height_pos c)
  have A : AnalyticOnNhd ℂ (numerator c) (ball 0 (height c)) :=
    fun _ t ↦ analytic (mem_ball_zero_iff.mp t)
  have M : MapsTo (fun z ↦ a*z) (ball (0:ℂ) (height c)) (ball 0 (height c)) := by
    intro z u
    rw [mem_ball_zero_iff,norm_mul]
    exact (mul_le_of_le_one_left (_root_.norm_nonneg z) (h.trans (height_bound c))).trans_lt
      (mem_ball_zero_iff.mp u)
  have E := iteratedDerivWithin_comp_const_smul (n:=j) m o.uniqueDiffOn
    (A.contDiffOn o.uniqueDiffOn) a M
  rw [iteratedDerivWithin_of_isOpen o m,mul_zero,iteratedDerivWithin_of_isOpen o m,
    smul_eq_mul] at E
  unfold scale
  rw [← coefficients c j,coeff,coeff,E,mul_div_assoc]

public lemma curve_eq (v : a ≠ 0) (s : z ≠ 0) (c : ℂ) :
    curve c a z = a*external c (a*z⁻¹) := by
  rw [curve,scale,off (mul_ne_zero v (inv_ne_zero s))]
  field_simp

public lemma curve_injective (v : a ≠ 0) (h : ‖a‖ ≤ height c) :
    InjOn (curve c a) (norm_Ioi 1) := by
  have H (z : ℂ) (b : 1 < ‖z‖) :
      z ≠ 0 ∧ 0 < ‖a*z⁻¹‖ ∧ ‖a*z⁻¹‖ < height c := by
    have t := norm_pos_iff.mp (one_pos.trans b)
    exact ⟨t,norm_pos_iff.mpr (mul_ne_zero v (inv_ne_zero t)),
      inside v h (by rw [norm_inv];exact inv_lt_one_of_one_lt₀ b)⟩
  intro z g w m e
  have y := H z g
  have t := H w m
  rw [curve_eq v y.1,curve_eq v t.1] at e
  exact inv_injective (mul_left_cancel₀ v (external_injOn_of_ext c y.2 t.2
    (mul_left_cancel₀ v e)))
end Dynamical
end
end MandelbrotArea.Faber
