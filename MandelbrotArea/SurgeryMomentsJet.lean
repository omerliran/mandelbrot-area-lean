module

public import MandelbrotArea.SurgeryMomentsRule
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
# The main cardioid makes zero signed quartic contribution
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
public lemma response_an : AnalyticOnNhd ℂ (deriv quarticVelocity) attracting :=
  TestResponse.holomorphic.deriv.mono (interior_maximal all_subset attracting_open)

public theorem jet :
    deriv quarticVelocity 0 = 0 ∧ deriv (deriv quarticVelocity) 0 = 0 := by
  have y : parameter 0 = 0 := by simp [parameter]
  have t : ‖(0:ℂ)‖ < 1 := by simp
  have v := cardioid_deriv t
  rw [y] at v
  have j := mem_ball_zero_iff.mpr t
  have a := (response_an (parameter 0) (cardioid_in ⟨0,j,rfl⟩)).differentiableAt.hasDerivAt
  have b := a.comp (0:ℂ) (parameter_deriv 0)
  have w := ((((hasDerivAt_id' (0:ℂ)).div_const 2).fun_pow 2).const_mul (-6:ℂ))
  have e := (b.congr_of_eventuallyEq (show (fun z : ℂ ↦ -6*(z/2)^2) =ᶠ[𝓝 (0:ℂ)]
      deriv quarticVelocity ∘ parameter from (isOpen_ball.eventually_mem j).mono
        fun _ h ↦ (cardioid_deriv (mem_ball_zero_iff.mp h)).symm)).unique w
  rw [y] at e
  norm_num at v e
  exact ⟨v,e⟩

public theorem cardioid_response :
    (∫ c in cardioid, deriv quarticVelocity c) = 0 := by
  rw [cardioid_quadrature (response_an.mono cardioid_in)
    (response_integrable.mono_set cardioid_in),jet.1,jet.2,smul_zero,smul_zero,sub_self]
end AreaMoments

end
end MandelbrotArea.Periods.Surgery
