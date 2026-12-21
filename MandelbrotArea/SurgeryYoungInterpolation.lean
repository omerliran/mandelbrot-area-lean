module

public import MandelbrotArea.SurgeryYoungTest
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

/-!
# Interpolation between variation and maximum increment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Young

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}
variable {η τ H K T μ α β ρ : ℝ}
variable {A₁ : ℕ → ℂ → ℂ} {J : ℕ → ℕ → ℝ}

open Punctures.Contacts

variable {U : ℕ → ℝ} {p : ℝ}

public lemma Variation.raise (v : Variation J p n A) (h : ∀ i j, 0 ≤ J i j)
    (a : 0 < p) (b : 0 ≤ β) (e : 0 ≤ ε)
    (u : ∀ i j, i ≤ j → j ≤ n → J i j ≤ ε) :
    Variation J (p+β) n (ε^β*A) := by
  intro m f z t
  have H {i j} (y : i ≤ j) (d : j ≤ m) : f i ≤ f j := by
    induction j, y using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (z _ d)
  apply le_trans _ (mul_le_mul_of_nonneg_left (v _ _ z t) (Real.rpow_nonneg e β))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i y
  have x := Finset.mem_range.mp y
  have l := u _ _ (z _ x) ((H x le_rfl).trans t)
  have q := h (f i) (f (i+1))
  dsimp only
  rcases q.eq_or_lt with g|g
  · rw [← g,Real.zero_rpow (add_pos_of_pos_of_nonneg a b).ne',
      Real.zero_rpow a.ne',mul_zero]
  rw [Real.rpow_add g,mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow q l b) (Real.rpow_nonneg q _)

public lemma Variation.increment (v : Variation J p n A) (a : i ≤ j) (b : j ≤ n) :
    (J i j)^p ≤ A := by
  let f (k : ℕ) := if k = 0 then i else j
  have h : ∀ k < 1, f k ≤ f (k+1) := by
    intro k t
    rw [show k = 0 by omega]
    exact a
  simpa [f] using v 1 f h b

public lemma Variation.largeExponent (v : Variation J p n A)
    (h : ∀ i j, 0 ≤ J i j) (a : 0 < p) (b : 0 ≤ β) (k : 0 ≤ A) :
    Variation J (p+β) n ((A^p⁻¹)^β*A) := by
  apply v.raise h a b (by positivity)
  intro i j e t
  have X := Real.rpow_le_rpow (Real.rpow_nonneg (h i j) _)
    (v.increment e t) (inv_pos.mpr a).le
  rwa [Real.rpow_rpow_inv (h _ _) a.ne'] at X
end Young

end
end MandelbrotArea.Periods.Surgery
