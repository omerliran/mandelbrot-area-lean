module

public import MandelbrotArea.SurgeryEnergyCoeffs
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
# Integrating the time coefficients without a boundary hypothesis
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
@[expose] public def weight (A : Atlas T) (n : ℕ) (c : ℂ) :=
  ENNReal.ofReal (‖row A n c‖^2)

public lemma measured (A : Atlas T) (n : ℕ) :
    AEMeasurable (weight A n) (volume.restrict attracting) :=
  (((row_analytic A n).continuousOn.norm.pow 2).aemeasurable
    attracting_open.measurableSet).ennreal_ofReal

@[expose] public def cost (A : Atlas T) (n : ℕ) :=
  ∫⁻ z in attracting, weight A n z

public theorem damped (A : Atlas T) (p : 0 ≤ R) (q : R < 1) (J : Finset ℕ) :
    ∑ j ∈ J, ENNReal.ofReal ((R^2)^j) * cost A j ≤ ENNReal.ofReal (16*π) := by
  let W := fun j z ↦ ENNReal.ofReal ((R^2)^j) * weight A j z
  have d : ∀ j, AEMeasurable (W j) (volume.restrict attracting) :=
    fun j ↦ aemeasurable_const.mul (measured A j)
  have v : ∀ j, ENNReal.ofReal ((R^2)^j) * cost A j =
      ∫⁻ z in attracting, W j z :=
    fun j ↦ (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  simp_rw [v]
  rw [← lintegral_finsetSum' J (fun j _ ↦ d j)]
  refine le_trans ?_ (budget A p q)
  apply setLIntegral_mono' attracting_open.measurableSet
  intro z m
  have h := Dynamical.norm_disk (slope_time A m) p q
  have b := (h.summable.sum_le_tsum J (fun i _ ↦ by positivity)).trans_eq h.tsum_eq
  change ∑ j ∈ J, W j z ≤ _
  have y := ENNReal.ofReal_le_ofReal b
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity)] at y
  apply le_trans (le_of_eq _) y
  apply Finset.sum_congr rfl
  intro j _
  rw [ENNReal.ofReal_mul (sq_nonneg _),mul_comm]
  rfl
end TimeEnergy

end
end MandelbrotArea.Periods.Surgery
