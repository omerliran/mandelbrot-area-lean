module

public import MandelbrotArea.TraceFieldCell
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

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A countable partition forces the transformed slope error to vanish
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Field
open Form
open Slope
open Weak Green Directional Fiber Compare
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

variable {ε : ℝ} {e p a₁ a₂ a₃ a₄ : P} {I : Filter ℕ}

variable {ν : Measure P} {F : ℕ → Measure P} {J : Ultrafilter ℕ} {X Y : Set P}

variable {φ ψ : P → ℝ} {G G' : ℕ → P → ℝ} {A₀ A₁ : P → ℝ} {d₀ : P → P}

open TopologicalSpace

public theorem bound (H : System μ V) (r : 0 < ε) :
    (∫⁻ p in next ⁻¹' patch, defect μ V p ∂vert V) ≤
      4 * ENNReal.ofReal (ε^2) * vert V patch := by
  let W (n : ℕ) := patch ∩ (Form.slope μ V ⁻¹' ball (denseSeq ℂ n) ε)
  have b (n : ℕ) : MeasurableSet (W n) :=
    patch_open.measurableSet.inter ((Form.slope_borel μ V) measurableSet_ball)
  have t : (⋃ n, disjointed W n) = patch := by
    rw [iUnion_disjointed]
    refine subset_antisymm (iUnion_subset fun _ ↦ inter_subset_left) ?_
    intro p e
    obtain ⟨i,u⟩ := (denseRange_denseSeq ℂ).exists_dist_lt (Form.slope μ V p) r
    exact mem_iUnion.mpr ⟨i,e,u⟩
  have D {i j : ℕ} (hij : i ≠ j) :
      Disjoint (next ⁻¹' disjointed W i) (next ⁻¹' disjointed W j) :=
    Set.disjoint_left.mpr fun _ x y ↦ Set.disjoint_left.mp (disjoint_disjointed W hij) x y
  rw [← t,preimage_iUnion,lintegral_iUnion
    (fun i ↦ (MeasurableSet.disjointed b i).preimage regular_next.continuous.measurable)
    (fun _ _ h ↦ D h),measure_iUnion (disjoint_disjointed W) (MeasurableSet.disjointed b),
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i ↦ cell (w:=denseSeq ℂ i) H (MeasurableSet.disjointed b i)
    ((disjointed_subset W i).trans inter_subset_left) ?_
  intro p z
  have U := (disjointed_subset W i z).2
  rw [← dist_eq_norm]
  exact le_of_lt U

public theorem zero (H : System μ V) :
    (∫⁻ p in next ⁻¹' patch, defect μ V p ∂vert V) = 0 := by
  have T : Tendsto (fun ε : ℝ ↦ ε^2) (𝓝[>] 0) (𝓝 0) := by
    have Y : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using Y.pow 2
  have A := ENNReal.Tendsto.mul_const
    (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal T) (Or.inr (by norm_num : (4:ℝ≥0∞) ≠ ∞)))
    (Or.inr (measure_ne_top (vert V) patch))
  simp only [ENNReal.ofReal_zero,mul_zero,zero_mul] at A
  exact le_zero_iff.mp (ge_of_tendsto A ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from
    self_mem_nhdsWithin).mono fun _ h ↦ bound H h))
end Field
end Tube

end
end MandelbrotArea.Periods.Backward
