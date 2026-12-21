module

public import MandelbrotArea.TraceCompareLaw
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

/-!
# Projection of the vertical directional measure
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
namespace Compare
open Weak Green Directional Fiber
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

public lemma fiber_point (n : ℕ) (p : P) :
    ENNReal.ofReal (portion fiber n p) ≤
      ((2:ℝ≥0∞)^n)⁻¹ * uncurry (phase n) p := by
  rw [fiber,portion_eq,Green.right]
  simp only [uncurry,phase,diskMass]
  by_cases b : ‖(quad p.1)^[n] p.2‖ ≤ 1
  · rw [ite_eq_left b,one_mul,jac,← ENNReal.ofReal_ofNat (n:=2),
      ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.ofReal_inv_of_pos (by positivity),← ENNReal.ofReal_mul (by positivity)]
    have W : Weak.weight (Green.poly n p) ≤ 1 :=
      max_le zero_le_one (sub_le_self _ (sq_nonneg _))
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (by positivity) W).trans
        (half_le_self (sq_nonneg _))) (by positivity)
  have M : Weak.weight (Green.poly n p) = 0 := by
    rw [Weak.weight,max_eq_left]
    exact sub_nonpos.mpr (one_le_pow₀ (not_le.mp b).le)
  simp [M]

public lemma fiber_total (n : ℕ) (b : MeasurableSet S) :
    (component unit_fiber n : Measure P) (S ×ˢ (univ : Set ℂ)) ≤
      (NNReal.pi : ℝ≥0∞) * volume S := by
  change Directional.sequence fiber n _ ≤ _
  rw [sequence_apply _ _ (b.prod MeasurableSet.univ)]
  refine le_trans (lintegral_mono_set inter_subset_left) ?_
  refine le_trans (lintegral_mono (fiber_point n)) ?_
  rw [lintegral_const_mul' _ _ (by finiteness)]
  change _ * (∫⁻ p in S ×ˢ (univ : Set ℂ), uncurry (phase n) p ∂volume.prod volume) ≤ _
  rw [setLIntegral_prod _ (measurable_phase n).aemeasurable]
  simp only [Measure.restrict_univ,uncurry]
  refine le_trans (mul_le_mul_right (lintegral_mono (fun c ↦ plane n c)) _) ?_
  rw [setLIntegral_const,mul_assoc ((2:ℝ≥0∞)^n),ENNReal.inv_mul_cancel_left
    (by positivity) (by finiteness)]
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
