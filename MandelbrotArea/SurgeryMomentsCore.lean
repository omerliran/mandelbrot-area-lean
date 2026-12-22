module

public import MandelbrotArea.SurgeryMomentsJet
public import MandelbrotArea.SurgeryMomentsBall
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
# Quadrature and signed area response on the two principal components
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
public theorem bulb_quadrature (a : AnalyticOnNhd ℂ f bulb) (h : IntegrableOn f bulb) :
    (∫ c in bulb, f c) = (π/16) • f (-1) := by
  rw [bulb,ball_quadrature (by norm_num : (0:ℝ)<1/4) a h]
  congr 1
  ring

public lemma core_in : core ⊆ attracting := union_subset cardioid_in bulb_in

public theorem core_quadrature (a : AnalyticOnNhd ℂ f core) (h : IntegrableOn f core) :
    (∫ z in core, f z) = (3*π/8) • f 0 - (π/16) • deriv f 0 + (π/16) • f (-1) := by
  have i := h.mono_set (show cardioid ⊆ core from subset_union_left)
  have j := h.mono_set (show bulb ⊆ core from subset_union_right)
  rw [core,setIntegral_union disjoint_parts measurableSet_ball i j,
    cardioid_quadrature (a.mono subset_union_left) i,
    bulb_quadrature (a.mono subset_union_right) j]

public theorem bulb_response :
    (∫ c in bulb, deriv quarticVelocity c) = -3*(π:ℂ)/16 := by
  rw [bulb_quadrature (response_an.mono bulb_in) (response_integrable.mono_set bulb_in),
    bulb_deriv (mem_ball_self (by norm_num : (0:ℝ)<1/4)),Complex.real_smul]
  push_cast
  ring

public theorem core_response :
    (∫ c in core, deriv quarticVelocity c) = -3*(π:ℂ)/16 := by
  rw [core,setIntegral_union disjoint_parts measurableSet_ball
    (response_integrable.mono_set cardioid_in) (response_integrable.mono_set bulb_in),
    cardioid_response,zero_add,bulb_response]
end AreaMoments

end
end MandelbrotArea.Periods.Surgery
