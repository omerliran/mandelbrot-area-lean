module

public import MandelbrotArea.SurgeryEnergyEnvelope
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
# The global square integral of the velocity derivative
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
public lemma finite_attracting : volume attracting ≠ ⊤ :=
  measure_ne_top_of_subset all_subset Interior.finite_M

public lemma first_square (A : Atlas T) :
    IntegrableOn (fun z ↦ ‖deriv (speed A) z‖^2) attracting := by
  refine (full_integrable A).integrable.mono_nonneg
    ((speed_analytic A).deriv.continuousOn.norm.pow 2 |>.aestronglyMeasurable
      attracting_open.measurableSet) (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
  filter_upwards [ae_restrict_mem attracting_open.measurableSet] with z h
  exact le_trans (le_add_of_nonneg_left zero_le_one) (first_two A h)

public theorem first_integrable (A : Atlas T) :
    IntegrableOn (deriv (speed A)) attracting := by
  refine (full_integrable A).integrable.mono'
    ((speed_analytic A).deriv.continuousOn.aestronglyMeasurable
      attracting_open.measurableSet) ?_
  filter_upwards [ae_restrict_mem attracting_open.measurableSet] with z h
  exact le_trans (by nlinarith [sq_nonneg (‖deriv (speed A) z‖-1)]) (first_two A h)

public theorem first_bound (A : Atlas T) :
    (∫ z in attracting, ‖deriv (speed A) z‖^2) ≤ 16*π - volume.real attracting := by
  have d : IntegrableOn (fun _ ↦ (1:ℝ)) attracting := integrableOn_const finite_attracting
  have y := (integral_mono_ae (d.integrable.add (first_square A).integrable)
    (full_integrable A).integrable ((ae_restrict_mem attracting_open.measurableSet).mono
      fun _ h ↦ first_two A h)).trans (full_le A)
  simp only [Pi.add_apply] at y
  rw [integral_add d (first_square A),setIntegral_const,smul_eq_mul,mul_one] at y
  exact le_sub_iff_add_le'.mpr y
end TimeEnergy

end
end MandelbrotArea.Periods.Surgery
