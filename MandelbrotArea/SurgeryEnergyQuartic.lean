module

public import MandelbrotArea.SurgeryEnergyFirst
public import MandelbrotArea.SurgeryAtlasSpeed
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
# Unconditional square integrability for the quartic response
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace TimeEnergy
open Real (circleAverage)
open Perturbation Hybrid
open AtlasMotion
open scoped ENNReal
open MandelbrotArea.Faber
open scoped ComplexConjugate
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ t₁ h₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
open Susceptibility.Phase.Blocks.KernelModulus

public theorem quartic_first (A : Atlas quarticFamily) (m : c ∈ attracting) :
    deriv (speed A) c * 131072 = deriv quarticVelocity c := by
  rw [← slope_deriv A m]
  exact slope_quartic A m

public theorem response_integrable : IntegrableOn (deriv quarticVelocity) attracting := by
  obtain ⟨A⟩ := AtlasMotion.atlas
  exact ((first_integrable A).integrable.mul_const (131072:ℂ)).congr
    ((ae_restrict_mem attracting_open.measurableSet).mono fun _ h ↦ quartic_first A h)

public theorem response_eq (A : Atlas quarticFamily) (m : c ∈ attracting) :
    ‖deriv (speed A) c‖^2 * 131072^2 = ‖deriv quarticVelocity c‖^2 := by
  rw [← quartic_first A m,norm_mul,mul_pow]
  norm_num

public theorem response_square :
    IntegrableOn (fun z ↦ ‖deriv quarticVelocity z‖^2) attracting := by
  obtain ⟨A⟩ := AtlasMotion.atlas
  exact ((first_square A).integrable.mul_const ((131072:ℝ)^2)).congr
    ((ae_restrict_mem attracting_open.measurableSet).mono fun _ h ↦ response_eq A h)

public theorem response_bound :
    (∫ z in attracting, ‖deriv quarticVelocity z‖^2) ≤
      (16*π - volume.real attracting) * 131072^2 := by
  obtain ⟨A⟩ := AtlasMotion.atlas
  have v := mul_le_mul_of_nonneg_right (first_bound A) (sq_nonneg (131072:ℝ))
  rw [← integral_mul_const] at v
  exact (setIntegral_congr_fun attracting_open.measurableSet
    (fun _ h ↦ (response_eq A h).symm)).le.trans v
end TimeEnergy

end
end MandelbrotArea.Periods.Surgery
