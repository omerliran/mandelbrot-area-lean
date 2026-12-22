module

public import MandelbrotArea.SurgeryAreaSeriesDensity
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

/-!
# Termwise area expansion for an arbitrary measurable selection
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace AreaSeries
open Real (circleAverage)
open Perturbation (Atlas)
open AtlasMotion
open scoped ENNReal
open TimeEnergy
open Susceptibility.Phase.Blocks.KernelModulus
open scoped ComplexConjugate
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ t₁ h₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
@[expose] public def term (A : Atlas T) (e : ℂ) (S : Set ℂ) (n : ℕ) :=
  ∫ z in S, part A e n z

public theorem term_le (A : Atlas T) (e : ℂ) (n : ℕ) (u : MeasurableSet S)
    (m : S ⊆ attracting) : ‖term A e S n‖ ≤ cap A S * ‖e‖^n :=
  (norm_integral_le_integral_norm _).trans (part_norm A e n u m)

public theorem area_series (A : Atlas T) (p : ‖e‖ < 1) (u : MeasurableSet S)
    (m : S ⊆ attracting) :
    HasSum (term A e S) (volume.real (move A e '' S)) := by
  have d : Summable (fun n ↦ ∫ z in S, ‖part A e n z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ part_norm A e n u m)
      ((hasSum_geometric_of_lt_one (norm_nonneg _) p).summable.mul_left _)
  have a := hasSum_integral_of_summable_integral_norm
    (fun n ↦ ((part_integrable A e n).mono_set m).integrable) d
  rw [image_real A p u m,← setIntegral_congr_fun u
    (show EqOn (fun z ↦ ∑' n, part A e n z) (fun z ↦ ‖slopeAt A e z‖^2) S from
      fun _ h ↦ (jacobian_series A p (m h)).tsum_eq)]
  exact a

public theorem term_zero (A : Atlas T) (e : ℂ) (S : Set ℂ) :
    term A e S 0 = volume.real S := by
  simp only [term,part_zero,setIntegral_const,smul_eq_mul,mul_one]
end AreaSeries

end
end MandelbrotArea.Periods.Surgery
