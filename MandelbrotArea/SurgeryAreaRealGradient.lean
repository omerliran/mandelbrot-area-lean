module

public import MandelbrotArea.SurgeryAreaRealOne
public import MandelbrotArea.SurgeryAreaRealTwo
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
# Exact spatial derivatives on the two principal components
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
public theorem bulb_deriv (h : c ∈ Interior.bulb) :
    deriv quarticVelocity c = 3+6*c := by
  have y : HasDerivAt (fun z : ℂ ↦ 1+3*z+3*z^2) (3+6*c) c := by
    refine ((((hasDerivAt_id' c).const_mul (3:ℂ)).const_add (1:ℂ)).fun_add
      ((hasDerivAt_pow 2 c).const_mul (3:ℂ))).congr_deriv ?_
    push_cast
    ring
  exact (y.congr_of_eventuallyEq
    ((isOpen_ball.eventually_mem h).mono fun _ b ↦ bulb_value b)).deriv

public theorem cardioid_deriv (m : ‖u‖ < 1) :
    deriv quarticVelocity (Interior.parameter u) = -6*(u/2)^2 := by
  have a := mem_ball_zero_iff.mpr m
  have w := cardioid_in ⟨u,a,rfl⟩
  have b := TestResponse.holomorphic _ (interior_maximal all_subset attracting_open w)
  have d := b.differentiableAt.hasDerivAt.comp u (parameter_deriv u)
  have j := (hasDerivAt_id' u).div_const (2:ℂ)
  have y := ((j.fun_pow 4).const_mul (3:ℂ)).fun_sub ((j.fun_pow 3).const_mul (2:ℂ))
  have k := (d.congr_of_eventuallyEq (show (fun z : ℂ ↦ 3*(z/2)^4-2*(z/2)^3) =ᶠ[𝓝 u]
      quarticVelocity ∘ Interior.parameter from (isOpen_ball.eventually_mem a).mono
      fun _ h ↦ (cardioid_value (mem_ball_zero_iff.mp h)).symm)).unique y
  apply mul_right_cancel₀ (show (1-u)/2 ≠ 0 from div_ne_zero
    (sub_ne_zero.mpr (by intro e; rw [← e,norm_one] at m; exact lt_irrefl _ m)) two_ne_zero)
  rw [k]
  push_cast
  ring
end AreaReal

end
end MandelbrotArea.Periods.Surgery
