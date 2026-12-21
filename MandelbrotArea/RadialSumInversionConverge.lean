module

public import MandelbrotArea.RadialSumInversionRemainder
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Convergence of the three unweighted expansions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}



variable {φ : ℂ → ℝ≥0∞} {G : ι → ℂ → ℂ}
namespace Moments
variable {l : ℕ} {w₀ : ℝ}
namespace Inversion
open Passage
variable {E Y₀ : Set ℂ} {u v₁ : ℂ → ℂ} {J P₀ : ℝ}

@[expose] public def bound (n : ℕ) := (1+(n:ℝ))*(143/144)^n

public lemma zero_bound : Tendsto bound atTop (𝓝 0) := by
  have e : (0:ℝ) ≤ 143/144 := by norm_num
  have l : (143:ℝ)/144 < 1 := by norm_num
  have y := (tendsto_pow_atTop_nhds_zero_of_lt_one e l).add
    (tendsto_self_mul_const_pow_of_lt_one e l)
  unfold bound
  simpa only [add_mul,one_mul,zero_add] using y

public theorem error (h : Region E) (n : ℕ) :
    0 ≤ volume.real E - ∑ j ∈ Finset.range n, slice (data E) j ∧
    volume.real E - ∑ j ∈ Finset.range n, slice (data E) j ≤ volume.real E*bound n := by
  rw [remainder h]
  have l (c) (e : c ∈ E) : 0 ≤ restWeight n c ∧ restWeight n c ≤ bound n := by
    obtain ⟨a,b⟩ := h.bounds e
    have p := sub_nonneg.mpr b
    have t : 0 ≤ weight c := sq_nonneg _
    unfold restWeight bound
    refine ⟨by positivity,mul_le_mul ?_ (pow_le_pow_left₀ p
      (by linarith only [a]) n) (by positivity) (by positivity)⟩
    exact add_le_add_right (mul_le_of_le_one_right (by positivity) b) _
  constructor
  · exact integral_nonneg_of_ae ((ae_restrict_mem h.measurable).mono
      fun c p ↦ (l c p).1)
  have y := setIntegral_mono_on (rest_integrable h n)
    (show IntegrableOn (fun _ : ℂ ↦ bound n) E from integrableOn_const h.finite) h.measurable (fun c p ↦ (l c p).2)
  rwa [setIntegral_const,smul_eq_mul] at y

public theorem recover_area (h : Region E) : HasSum (slice (data E)) (volume.real E) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (slice_nonneg h)]
  have y := zero_bound.const_mul (volume.real E)
  rw [mul_zero] at y
  have u := squeeze_zero (fun n ↦ (error h n).1) (fun n ↦ (error h n).2) y
  have v := (tendsto_const_nhds (x:=volume.real E)).sub u
  simpa only [sub_sub_cancel,sub_zero] using v
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
