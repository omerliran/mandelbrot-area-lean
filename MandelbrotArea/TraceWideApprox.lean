module

public import MandelbrotArea.TraceWideLimit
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

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Approximation for a uniform bound on open fibers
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
namespace Wide
open Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ}

open Weak
variable {μ : Space} {B : ℝ≥0∞} {ν : Measure ℂ}

public lemma continuous_approx [IsFiniteMeasure ν] (F : Integrable f ν) :
    ∃ g : ℕ → ℂ → ℂ, (∀ i, Continuous (g i)) ∧
      ∀ᵐ c ∂ν, Tendsto (fun i ↦ g i c) atTop (𝓝 (f c)) := by
  have V (i : ℕ) := (memLp_one_iff_integrable.mpr F).exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr (positive i)).ne'
  choose g E using V
  have L : Tendsto (fun i ↦ eLpNorm (g i - f) 1 ν) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun i ↦ ENNReal.ofReal (radius i)) atTop (𝓝 0) from
        by simpa using ENNReal.tendsto_ofReal shrinking) (fun _ ↦ bot_le) _
    intro i
    change eLpNorm (g i - f) 1 ν ≤ _
    rw [eLpNorm_sub_comm]
    exact (E i).2.1
  obtain ⟨w,_,M⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero L).exists_seq_tendsto_ae
  exact ⟨fun i ↦ g (w i),fun i ↦ (E (w i)).2.2.1,M⟩

public lemma stable_bound {U : Set (ℂ × ℂ)} {V : ℕ → Set (ℂ × ℂ)}
    (a : ∀ᵐ x ∂(μ : Measure (ℂ × ℂ)), x ∈ U → ∀ᶠ i in atTop, x ∈ V i)
    (b : ∀ i, (μ : Measure (ℂ × ℂ)) (V i) ≤ B) :
    (μ : Measure (ℂ × ℂ)) U ≤ B := by
  let W (i : ℕ) := {x | ∀ j ≥ i, x ∈ V j}
  have m : Monotone W := fun _ _ u _ v j h ↦ v j (u.trans h)
  have k : U ≤ᵐ[(μ : Measure (ℂ × ℂ))] ⋃ i, W i := by
    filter_upwards [a] with x h p using mem_iUnion.mpr (eventually_atTop.mp (h p))
  apply (measure_mono_ae k).trans
  apply le_of_tendsto (tendsto_measure_iUnion_atTop m)
  exact Eventually.of_forall fun i ↦
    (measure_mono (show W i ⊆ V i from fun x h ↦ h i le_rfl)).trans (b i)
end Wide
end Tube

end
end MandelbrotArea.Periods.Backward
