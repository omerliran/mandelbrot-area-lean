module

public import MandelbrotArea.SurgeryAtlasGradient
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

/-!
# A global square integral bound by disjointness of the images
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace AtlasMotion
open Real (circleAverage)
open Perturbation Hybrid
open Susceptibility.Phase.Blocks.KernelModulus
open scoped ComplexConjugate
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
open scoped ENNReal

/-- Change of variables simultaneously on any measurable selection of
the open attracting locus. -/
public theorem image_area (A : Atlas T) (p : ‖e‖ < 1)
    (u : MeasurableSet S) (m : S ⊆ attracting) :
    volume (move A e '' S) = ∫⁻ z in S, ENNReal.ofReal (‖slopeAt A e z‖^2) := by
  have d := (slice A p).mono m
  have y : ∀ z ∈ S, HasFDerivWithinAt (move A e) (fderiv ℝ (move A e) z) S z :=
    fun z h ↦ ((d z h).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have a := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume u y
    ((injective A p).mono m) (fun _ ↦ (1:ℝ≥0∞))
  rw [setLIntegral_const,one_mul] at a
  refine a.trans (setLIntegral_congr_fun u ?_)
  intro z h
  simp only [Complex.fderiv_det (d z h).differentiableAt,abs_sq,mul_one,slopeAt]

public theorem image_real (A : Atlas T) (p : ‖e‖ < 1)
    (u : MeasurableSet S) (m : S ⊆ attracting) :
    volume.real (move A e '' S) = ∫ z in S, ‖slopeAt A e z‖^2 := by
  have d := (slice A p).mono m
  have y : ∀ z ∈ S, HasFDerivWithinAt (move A e) (fderiv ℝ (move A e) z) S z :=
    fun z h ↦ ((d z h).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have a := integral_image_eq_integral_abs_det_fderiv_smul volume u y
    ((injective A p).mono m) (fun _ ↦ (1:ℝ))
  rw [setIntegral_const,smul_eq_mul,mul_one] at a
  refine a.trans (setIntegral_congr_fun u ?_)
  intro z h
  simp only [Complex.fderiv_det (d z h).differentiableAt,abs_sq,smul_eq_mul,mul_one,slopeAt]

public theorem bound (A : Atlas T) (p : ‖e‖ < 1) :
    (∫⁻ z in attracting, ENNReal.ofReal (‖slopeAt A e z‖^2)) ≤
      ENNReal.ofReal (16*π) := by
  rw [← image_area A p attracting_open.measurableSet (Subset.refl _)]
  have j : move A e '' attracting ⊆ closedBall 0 4 := by
    rintro _ ⟨z,h,rfl⟩
    exact mem_closedBall_zero_iff.mpr (size A p h)
  apply (measure_mono j).trans
  rw [Complex.volume_closedBall,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16)]
  rw [← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]
  norm_num
end AtlasMotion

end
end MandelbrotArea.Periods.Surgery
