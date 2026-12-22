module

public import MandelbrotArea.SurgeryAreaSeriesDifferential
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
# Physical area derivative for the simultaneous quartic motion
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
public theorem quartic_integral (A : Atlas quarticFamily) (u : MeasurableSet S)
    (m : S ⊆ attracting) :
    (∫ z in S, deriv (speed A) z) * 131072 = ∫ z in S, deriv quarticVelocity z := by
  rw [← integral_mul_const]
  exact setIntegral_congr_fun u fun _ h ↦ quartic_first A (m h)

/-- Time is now the coefficient of the quartic term itself. -/
public theorem quartic_derivative (A : Atlas quarticFamily) (u : MeasurableSet S)
    (m : S ⊆ attracting) :
    HasFDerivAt (fun t : ℂ ↦ volume.real (move A (131072*t) '' S))
      (linear (∫ z in S, deriv quarticVelocity z)) 0 := by
  let L := ContinuousLinearMap.mul ℝ ℂ (131072:ℂ)
  have b : HasFDerivAt (fun e ↦ volume.real (move A e '' S))
      (linear (∫ z in S, deriv (speed A) z)) (L 0) := by
    rw [map_zero]
    exact area_derivative A u m
  have d := b.comp (0:ℂ) L.hasFDerivAt
  rw [← quartic_integral A u m]
  have v (I : ℂ) : (linear I).comp L = linear (I*131072) := by
    apply ContinuousLinearMap.ext
    intro z
    rw [ContinuousLinearMap.comp_apply,linear_apply,linear_apply]
    simp only [L,ContinuousLinearMap.mul_apply']
    congr 2
    ring
  rw [v] at d
  exact d
end AreaSeries

end
end MandelbrotArea.Periods.Surgery
