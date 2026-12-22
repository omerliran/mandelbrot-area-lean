module

public import MandelbrotArea.FoldResidueBoth
import Mathlib.Tactic.TFAE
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

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

import all MandelbrotArea.Rate

/-!
# Equivalence with a Hölder inverse on the closed postcritical set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace FoldResidue
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}
open OrbitFold
variable {U V₀ U' V' : Set ℂ} {q' : ℕ}

public theorem reverse (s : InfiniteReturns c) (h : Tail c k δ) (d : 0 < δ) :
    Reverse c k (δ/2^k) := by
  intro x X y Y
  have T : dist x y ≤ 2*max ‖x‖ ‖y‖ := by
    rw [dist_eq_norm]
    exact (norm_sub_le x y).trans (by
      rw [two_mul]
      exact add_le_add (le_max_left ..) (le_max_right ..))
  have v : δ*(max ‖x‖ ‖y‖)^k ≤ ‖x+y‖ := by
    rcases max_choice ‖x‖ ‖y‖ with b|b
    · rw [b]
      exact closed_pairs s h X Y
    rw [b,add_comm]
    exact closed_pairs s h Y X
  rw [factor,pow_succ,← mul_assoc,mul_comm (dist x y)]
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg T k)
    (by positivity : 0 ≤ δ/2^k))
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact v

/-- Equivalence of three conditions, with exponents allowed to vary. -/
public theorem equivalence (s : InfiniteReturns c) :
    List.TFAE [∃ k δ, 0 < δ ∧ Tail c k δ, ∃ k δ, 0 < δ ∧ Separated c k δ,
      ∃ k δ, 0 < δ ∧ Reverse c k δ] := by
  tfae_have 2 → 1 := by
    rintro ⟨k,δ,d,h⟩
    exact ⟨k,δ,d,h.tail⟩
  tfae_have 1 → 3 := by
    rintro ⟨k,δ,d,h⟩
    exact ⟨k,_,by positivity,reverse s h d⟩
  tfae_have 3 → 2 := by
    rintro ⟨k,δ,d,h⟩
    exact ⟨k+1,_,by positivity,h.separated d s⟩
  tfae_finish
end FoldResidue
end
end MandelbrotArea.Periods
