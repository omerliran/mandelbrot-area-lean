module

public import MandelbrotArea.SurgeryMomentsCore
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
# All holomorphic monomial moments on the two principal components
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
public lemma attracting_bound : attracting ⊆ closedBall 0 2 :=
  fun _ h ↦ mem_closedBall_zero_iff.mpr (critical_bound (all_subset h) 0)

public lemma id_integrable : IntegrableOn (fun z ↦ z) attracting :=
  (continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
    attracting_bound

public theorem first_moment :
    (∫ c in core, c) = -(π:ℂ)/8 := by
  have u : AnalyticOnNhd ℂ id core := fun _ _ ↦ analyticAt_id
  change (∫ c in core, id c) = _
  rw [core_quadrature u (id_integrable.mono_set core_in)]
  simp only [id_eq,deriv_id,Complex.real_smul]
  push_cast
  ring

public theorem higher_moment (v : 2 ≤ n) :
    (∫ c in core, c^n) = (π:ℂ)/16 * (-1)^n := by
  have u : AnalyticOnNhd ℂ (fun z ↦ z^n) core := fun _ _ ↦ analyticAt_id.fun_pow n
  have d : IntegrableOn (fun z ↦ z^n) core := ((continuous_id'.pow n).continuousOn.integrableOn_compact
    (isCompact_closedBall (0:ℂ) 2)).mono_set (core_in.trans attracting_bound)
  rw [core_quadrature u d,(hasDerivAt_pow n (0:ℂ)).deriv,
    zero_pow (by omega : n ≠ 0),zero_pow (by omega : n-1 ≠ 0),mul_zero,
    smul_zero,smul_zero,sub_zero,zero_add,Complex.real_smul]
  push_cast
  rfl

public theorem first_real :
    conj (∫ c in attracting, c) = ∫ c in attracting, c :=
  real_integral symmetric id_integrable (fun _ ↦ rfl)
end AreaMoments

end
end MandelbrotArea.Periods.Surgery
