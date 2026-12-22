module

public import MandelbrotArea.SurgeryMomentsWeight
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
# Pulling back the area integral over the cardioid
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
@[expose] public def pull (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((1-z)/4) * f (parameter z)

public lemma pull_analytic (a : AnalyticOnNhd ℂ f cardioid) :
    AnalyticOnNhd ℂ (pull f) (ball 0 1) := by
  intro z h
  exact ((analyticAt_const.sub analyticAt_id).div_const).mul
    ((a _ ⟨z,h,rfl⟩).comp_of_eq (parameter_analytic z h) rfl)

public lemma jacobian (f : ℂ → ℂ) (z : ℂ) :
    |(fderiv ℝ parameter z).det| • f (parameter z) = pairing (pull f) z := by
  rw [Complex.fderiv_det (parameter_deriv z).differentiableAt,(parameter_deriv z).deriv,
    abs_sq,Complex.real_smul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  simp only [pairing,pull,map_div₀,map_sub,map_one,map_ofNat]
  ring

public lemma parameter_has (z : ℂ) (_ : z ∈ ball 0 1) :
    HasFDerivWithinAt parameter (fderiv ℝ parameter z) (ball 0 1) z :=
  ((parameter_deriv z).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt

public lemma integral_pull (f : ℂ → ℂ) :
    (∫ c in cardioid, f c) = ∫ z in ball 0 1, pairing (pull f) z := by
  rw [cardioid,integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
    parameter_has parameter_inj f]
  simp_rw [jacobian]

public lemma pull_integrable (h : IntegrableOn f cardioid) :
    IntegrableOn (pairing (pull f)) (ball 0 1) := by
  rw [cardioid,integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_ball
    parameter_has parameter_inj f] at h
  simp_rw [jacobian] at h
  exact h
end AreaMoments

end
end MandelbrotArea.Periods.Surgery
