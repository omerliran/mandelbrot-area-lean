module

public import MandelbrotArea.SurgeryEnergyAngle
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
# One energy budget for every time radius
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
@[expose] public def energy (A : Atlas T) (R : ℝ) (c : ℂ) :=
  circleAverage (fun e ↦ ‖slopeAt A e c‖^2) 0 R

public lemma angle_eq (A : Atlas T) (p : 0 ≤ R) (q : R < 1) (m : c ∈ attracting) :
    ENNReal.ofReal (energy A R c) * ENNReal.ofReal (2*π) =
      ∫⁻ θ in Ioc 0 (2*π), ENNReal.ofReal (along A R c θ) := by
  have u : Continuous (along A R c) :=
    ((slope_time A m).continuousOn.comp_continuous (continuous_circleMap _ _)
      fun θ ↦ mem_ball_zero_iff.mpr (disk p q θ)).norm.pow 2
  have x : 0 < 2*π := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal u.integrableOn_Ioc
    (Eventually.of_forall (fun _ ↦ sq_nonneg _)),mul_comm,← ENNReal.ofReal_mul x.le]
  unfold energy
  rw [Real.circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le x.le,
    mul_inv_cancel_left₀ x.ne']
  rfl

public theorem budget (A : Atlas T) (p : 0 ≤ R) (q : R < 1) :
    (∫⁻ z in attracting, ENNReal.ofReal (energy A R z)) ≤ ENNReal.ofReal (16*π) := by
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr
    (by positivity : 0 < 2*π)).ne' ENNReal.ofReal_ne_top).mp
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (along_sum A p q)
  exact setLIntegral_mono' attracting_open.measurableSet fun _ h ↦ (angle_eq A p q h).le
end TimeEnergy

end
end MandelbrotArea.Periods.Surgery
