module

public import MandelbrotArea.FaberNoiseBoundary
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

import Mathlib.Analysis.Normed.Group.Tannery

public import Ray.Multibrot.PotentialLower
public import Mathlib.Analysis.Complex.JensenFormula

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Poisson

/-!
# The boundary second moment of an entire critical row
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
open Periods (critical critical_entire critical_bound critical_eq)
open Real (log)
open Finset (range)
open Block Layers
open Profile
namespace Noise
open Return
open InnerProductSpace
open Harmonic
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Access
open Periods.Renorm.Julia (value_iter)
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open MeromorphicOn

open Periods (attracting attracting_open all_subset)
variable {G H : ℂ → ℝ}

@[expose] public def wave (n : ℕ) := cascade 2 n
@[expose] public def modulus (n : ℕ) (x : ℝ × ℂ) := x.1^(2^n)*‖critical n x.2‖
@[expose] public def power (n : ℕ) :=
  (∫ θ in angles, ‖visit n θ‖^2)/(2*π)

public lemma regular (n : ℕ) : AnalyticOnNhd ℂ (wave n) (ball 0 1) :=
  fun _ e ↦ (cascade_analytic e).analyticAt

public lemma chart (n : ℕ) : Expansion (critical n) (wave n) (2^n) :=
  ⟨(critical_entire _).analyticAt,regular n,fun _ e ↦ cascade_chart e _⟩

public lemma wave_ne (n : ℕ) (e : z ∈ ball (0:ℂ) 1) : wave n z ≠ 0 := by
  by_cases p : z = 0
  · rw [p,wave,cascade_z0];exact one_ne_zero
  have u : z ∈ punctured := ⟨e,p⟩
  rw [wave,cascade_chart u]
  exact mul_ne_zero (pow_ne_zero _ p) (Visits.LocalSize.no_zero (safe_exterior u) _)

public lemma modulus_cont (n : ℕ) : Continuous (modulus n) :=
  (continuous_fst.pow _).mul ((critical_entire n).continuous.comp continuous_snd).norm

public lemma modulus_eq (n : ℕ) (u : z ∈ punctured) :
    ‖wave n z‖ = modulus n (‖z‖, param z) := by rw [wave,cascade_chart u,norm_mul,norm_pow];rfl

public lemma modulus_one (n : ℕ) (θ : ℝ) :
    modulus n (1,land θ) = ‖visit n θ‖ := by simp [modulus,visit]

public lemma power_limit (n : ℕ) :
    Tendsto (moment (wave n)) (𝓝[<] 1) (𝓝 (power n)) := by
  have a := pass_circle (G:=fun z ↦ ‖wave n z‖^2) (F:=fun x ↦ (modulus n x)^2)
    ((modulus_cont n).pow 2).continuousOn
    (fun _ e ↦ congrArg (·^2) (modulus_eq n e))
  have b := a.div_const (2*π)
  simp only [mul_div_cancel_left₀ _ (show 2*π ≠ 0 by positivity),modulus_one] at b
  exact b

public lemma power_le (n : ℕ) : power n ≤ 4 := by
  have t := along_integrable ((critical_entire n).continuous.norm.pow 2).continuousOn
  have a : IntegrableOn (fun _ ↦ (4:ℝ)) angles :=
    integrableOn_const (by rw [angles,Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
  have e : (∫ θ in angles, ‖visit n θ‖^2) ≤ ∫ _ in angles, (4:ℝ) := by
    apply integral_mono_ae t a
    filter_upwards [membership] with θ u
    exact (pow_le_pow_left₀ (_root_.norm_nonneg _) (critical_bound u n) 2).trans_eq (by norm_num)
  rw [power,div_le_iff₀ (by positivity)]
  refine e.trans_eq ?_
  rw [setIntegral_const,angles,Real.volume_real_Ioo,max_eq_left (by linarith [Real.pi_pos]),
    smul_eq_mul]
  ring
end Noise
end
end MandelbrotArea.Faber
