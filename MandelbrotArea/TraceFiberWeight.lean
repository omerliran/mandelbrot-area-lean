module

public import MandelbrotArea.TraceFiberPack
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

/-!
# A uniform inverse-square multiplicity bound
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
namespace Fiber
open Loose Wide
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {P : ℕ → Set ℂ} {X Y : ℂ → ℝ≥0∞} {B : ℝ≥0∞}

@[expose] public def cost (n : ℕ) (L b : ℝ) := 9*((n:ℝ)+1)^2*L/b

public lemma cost_pos (n : ℕ) (a : 0 < L) (p : 0 < b) : 0 < cost n L b := by
  unfold cost
  positivity

public lemma protect (a : 0 < L) (p : 0 < b) (v : Clear c z n b)
    (w : ∀ i ≤ n, ‖mulAt c z i‖ ≤ L*‖mulAt c z n‖) :
    Shield c z n b ((cost n L b)⁻¹ * ‖mulAt c z n‖⁻¹) := by
  have d := Loose.nonzero p v
  have t := cost_pos n a p
  refine ⟨p,by positivity,v,?_⟩
  intro i l
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (w i l) (by positivity)) (by positivity)) ?_
  unfold cost
  exact le_of_eq (by field_simp)

public theorem bound (a : 0 < L) (p : 0 < b) (u : b ≤ 1)
    (G : ∀ z ∈ S, ‖z‖ ≤ 3 ∧ Clear c z n b ∧
      ∀ i ≤ n, ‖mulAt c z i‖ ≤ L*‖mulAt c z n‖) :
    Bound ((quad c)^[n]) S (fee c n) (ENNReal.ofReal (16*cost n L b^2)) := by
  intro w I V
  let d (x : ℂ) := (cost n L b)⁻¹ * ‖mulAt c x n‖⁻¹
  have H (x : ℂ) (h : x ∈ I) : ‖x‖ ≤ 3 ∧ (quad c)^[n] x = w ∧ Shield c x n b (d x) := by
    obtain ⟨v,e⟩ := V _ h
    obtain ⟨k,q,y⟩ := G x v
    exact ⟨k,e,protect a p q y⟩
  have M := mul_le_mul_of_nonneg_right (pack H u) (sq_nonneg (cost n L b))
  rw [Finset.sum_mul] at M
  apply le_trans _ (ENNReal.ofReal_le_ofReal M)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro x _
  have v := cost_pos n a p
  unfold d
  rw [fee,← mul_pow,mul_right_comm,inv_mul_cancel₀ v.ne',one_mul]
end Fiber
end Tube

end
end MandelbrotArea.Periods.Backward
