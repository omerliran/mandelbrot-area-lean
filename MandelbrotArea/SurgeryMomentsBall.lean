module

public import MandelbrotArea.SurgeryMomentsAffine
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
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Ray.Misc.Complex

import Mathlib.Analysis.Calculus.Deriv.Prod

import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Area mean for integrable holomorphic functions on any disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace AreaMoments
open Real (circleAverage)
open Perturbation (Atlas)
open AtlasMotion
open scoped ENNReal
open TimeEnergy AreaSeries AreaReal
open Complex (I)
open MandelbrotArea.Interior
open Susceptibility.Phase.Blocks
open scoped ComplexConjugate
open Susceptibility.Phase.Blocks.KernelModulus
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ t₁ h₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
public theorem ball_quadrature (p : 0 < R) (a : AnalyticOnNhd ℂ f (ball c R))
    (h : IntegrableOn f (ball c R)) :
    (∫ z in ball c R, f z) = (π*R^2) • f c := by
  let g := fun z ↦ (R^2:ℝ) • f (affine c R z)
  have b : AnalyticOnNhd ℂ g (ball 0 1) := by
    intro z m
    have j : AnalyticAt ℂ (affine c R) z := by
      unfold affine
      exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    have e : affine c R z ∈ ball c R := by
      rw [← affine_image c p]
      exact mem_image_of_mem _ m
    simp only [g,Complex.real_smul]
    exact analyticAt_const.mul ((a _ e).comp_of_eq j rfl)
  have d : ∀ z ∈ ball 0 1, HasFDerivWithinAt (affine c R)
      (fderiv ℝ (affine c R) z) (ball 0 1) z :=
    fun z _ ↦ ((affine_deriv c R z).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have i := (affine_inj c p).injOn (s:=ball 0 1)
  have y (z : ℂ) : |(fderiv ℝ (affine c R) z).det| = R^2 := by
    rw [Complex.fderiv_det (affine_deriv c R z).differentiableAt,(affine_deriv c R z).deriv,
      abs_sq,Complex.norm_real,Real.norm_of_nonneg p.le]
  rw [← affine_image c p,integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    measurableSet_ball d i f] at h
  rw [← affine_image c p,integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_ball d i f]
  simp_rw [y] at h ⊢
  refine (disk_exhaust b h).trans ?_
  simp only [g,affine,mul_zero,add_zero,smul_smul]
end AreaMoments

end
end MandelbrotArea.Periods.Surgery
