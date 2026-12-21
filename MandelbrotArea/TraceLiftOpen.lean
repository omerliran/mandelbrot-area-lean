module

public import MandelbrotArea.TraceLiftInterior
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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.MeasureTheory.Measure.Portmanteau

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Smooth tests determine the mass of every open set
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Lift
open Compare
open Faber.Harmonic (angles)
open Weak Green Directional Fiber
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

variable {φ ψ : P → ℝ} {p : P} {χ : ℂ → ℝ}
variable {ν : Measure P}

public theorem approximate (v : IsOpen O) :
    ∃ f : ℕ → P → ℝ, (∀ n, ContDiff ℝ 2 (f n)) ∧ (∀ n, tsupport (f n) ⊆ box) ∧
    (∀ n p, ‖f n p‖ ≤ 1) ∧ ∀ p ∈ interior box,
      Tendsto (fun n ↦ f n p) atTop (𝓝 (O.indicator 1 p)) := by
  obtain ⟨g,e,u,b⟩ := (v.inter isOpen_interior).exists_contDiff_support_eq (n:=2)
  refine ⟨fun n p ↦ 1-(1-g p)^n,fun n ↦ contDiff_const.sub
    ((contDiff_const.sub u).pow n),?_,?_,?_⟩
  · intro n
    apply closure_minimal _ compact_box.isClosed
    intro p hp
    have V : g p ≠ 0 := by
      intro h
      exact hp (by simp [h])
    exact interior_subset ((show p ∈ O ∩ interior box from e ▸ mem_support.mpr V).2)
  · intro n p
    have h := b (mem_range_self p)
    have A := sub_nonneg.mpr h.2
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ A (sub_le_self _ h.1)))]
    exact sub_le_self _ (pow_nonneg A _)
  intro p h
  have E : g p ≠ 0 ↔ p ∈ O := by rw [← mem_support,e,mem_inter_iff,and_iff_left h]
  by_cases a : p ∈ O
  · have s := b (mem_range_self p)
    have T := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr s.2)
      (sub_lt_self _ (lt_of_le_of_ne s.1 (E.mpr a).symm))
    simpa [indicator_of_mem a] using T.const_sub 1
  have y : g p = 0 := not_ne_iff.mp (mt E.mp a)
  simp [y,indicator_of_notMem a]

public theorem open_mass (H : System μ V) (v : IsOpen O) :
    angular.real O = 8 * ((vert V).restrict over).real O := by
  obtain ⟨f,g,k,b,t⟩ := approximate v
  have U (ν : Measure P) [IsFiniteMeasure ν] (L : ∀ᵐ p ∂ν, p ∈ interior box) :
      Tendsto (fun n ↦ ∫ p, f n p ∂ν) atTop (𝓝 (ν.real O)) := by
    rw [← integral_indicator_one v.measurableSet]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun i ↦ (g i).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall (b n)) (L.mono t)
  exact tendsto_nhds_unique (U _ angular_box) (((U _ (vertical_box H)).const_mul 8).congr
    (fun n ↦ (smooth_test H (g n) (k n)).symm))
end Lift
end Tube

end
end MandelbrotArea.Periods.Backward
