module

public import MandelbrotArea.SurgeryEnergyPoint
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
# A real integrable envelope for all time coefficients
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
/-- Full time energy, including the constant term. -/
@[expose] public def full (A : Atlas T) (c : ℂ) :=
  ∑' n, ‖row A n c‖^2

public lemma full_nonneg (A : Atlas T) (c : ℂ) : 0 ≤ full A c :=
  tsum_nonneg fun _ ↦ sq_nonneg _

public lemma full_measured (A : Atlas T) :
    AEStronglyMeasurable (full A) (volume.restrict attracting) :=
  AEStronglyMeasurable.tsum (f:=fun n z ↦ ‖row A n z‖^2) fun n ↦
    ((row_analytic A n).continuousOn.norm.pow 2).aestronglyMeasurable attracting_open.measurableSet

public theorem full_budget (A : Atlas T) :
    (∫⁻ z in attracting, ENNReal.ofReal (full A z)) ≤ ENNReal.ofReal (16*π) := by
  refine le_trans (le_of_eq ?_) (all_coefficients A)
  exact setLIntegral_congr_fun attracting_open.measurableSet fun z m ↦
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (row_summable A m)

public theorem full_integrable (A : Atlas T) : IntegrableOn (full A) attracting :=
  ⟨full_measured A,(hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall (full_nonneg A))).mpr
    ((full_budget A).trans_lt ENNReal.ofReal_lt_top)⟩

public theorem full_le (A : Atlas T) :
    (∫ z in attracting, full A z) ≤ 16*π := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (full_nonneg A)) (full_measured A)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (full_budget A)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

public lemma first_two (A : Atlas T) (m : c ∈ attracting) :
    1 + ‖deriv (speed A) c‖^2 ≤ full A c := by
  have u := (row_summable A m).sum_le_tsum (Finset.range 2) (fun _ _ ↦ sq_nonneg _)
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,row_zero,
    norm_one,one_pow,row_one A m,full] using u
end TimeEnergy

end
end MandelbrotArea.Periods.Surgery
