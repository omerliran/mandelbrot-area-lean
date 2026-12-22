module

public import MandelbrotArea.SurgeryAreaRealIntegral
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
# Stationarity in the imaginary quartic direction
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace AreaReal
open Real (circleAverage)
open Perturbation (Atlas)
open AtlasMotion
open scoped ENNReal
open TimeEnergy AreaSeries
open Susceptibility.Phase.Blocks
open scoped ComplexConjugate
open Susceptibility.Phase.Blocks.KernelModulus
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ t₁ h₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
/-- The remaining real moment for the quartic direction, in ordinary area. -/
@[expose] public def moment :=
  (∫ z in attracting, deriv quarticVelocity z).re

public lemma moment_eq :
    ∫ z in attracting, deriv quarticVelocity z = (moment:ℂ) :=
  (Complex.conj_eq_iff_re.mp quartic_real).symm

public theorem full_derivative (A : Atlas quarticFamily) :
    HasFDerivAt (fun t : ℂ ↦ volume.real (move A (131072*t) '' attracting))
      ((2*moment) • Complex.reCLM) 0 := by
  have h := quartic_derivative A attracting_open.measurableSet (Subset.refl _)
  rw [moment_eq] at h
  have u : linear (moment:ℂ) = (2*moment) • Complex.reCLM := by
    apply ContinuousLinearMap.ext
    intro z
    rw [linear_apply]
    simp only [smul_apply,smul_eq_mul,Complex.reCLM_apply,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rwa [u] at h

public theorem imaginary_stationary (A : Atlas quarticFamily) :
    HasDerivAt (fun t : ℝ ↦ volume.real (move A (131072*(t*Complex.I)) '' attracting))
      0 0 := by
  have a : HasDerivAt (fun t : ℝ ↦ (t:ℂ)*Complex.I) Complex.I 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))).mul_const Complex.I
  have d := (full_derivative A).comp_hasDerivAt_of_eq (0:ℝ) a (by simp)
  simpa only [comp_def,smul_apply,Complex.reCLM_apply,Complex.I_re,
    smul_zero] using d
end AreaReal

end
end MandelbrotArea.Periods.Surgery
