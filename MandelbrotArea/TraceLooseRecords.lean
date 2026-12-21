module

public import MandelbrotArea.TraceLooseContract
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

/-!
# Counting the losses at suffix maxima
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
namespace Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

@[expose] public def TopAt (v : ℕ → ℝ) (n i : ℕ) : Prop :=
  ∀ j, i ≤ j → j ≤ n → v j ≤ v i

@[expose] public def records (v : ℕ → ℝ) (n i : ℕ) :=
  (Finset.Ico i n).filter (TopAt v n)

variable {v : ℕ → ℝ}

public lemma tail_subset (b : i ≤ j) : records v n j ⊆ records v n i := by
  apply Finset.filter_subset_filter
  intro k e
  exact Finset.mem_Ico.mpr ⟨b.trans (Finset.mem_Ico.mp e).1,(Finset.mem_Ico.mp e).2⟩

public lemma tail_strict (t : TopAt v n i) (d : i < n) :
    (records v n (i+1)).card < (records v n i).card := by
  apply Finset.card_lt_card
  refine ⟨tail_subset (Nat.le_succ _),?_⟩
  intro b
  have a := b (show i ∈ records v n i from
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,d⟩,t⟩)
  exact (Nat.not_succ_le_self i) (Finset.mem_Ico.mp (Finset.mem_filter.mp a).1).1

/-- Loss from the start to the end is paid only at suffix maxima. -/
public theorem compensate {B : ℝ} (p : 1 ≤ B) (u : 0 ≤ v n)
    (s : ∀ j < n, v j ≤ B * v (j+1)) (l : i ≤ n) :
    v i ≤ B^(records v n i).card * v n := by
  suffices ∀ k : ℕ, ∀ j ≤ n, n-j ≤ k → v j ≤ B^(records v n j).card * v n from
    this (n-i) i l le_rfl
  intro k
  induction k with
  | zero =>
    intro j b y
    obtain rfl : j = n := by omega
    exact le_mul_of_one_le_left u (one_le_pow₀ p)
  | succ k ih =>
    intro j b y
    rcases b.eq_or_lt with rfl|d
    · exact le_mul_of_one_le_left u (one_le_pow₀ p)
    by_cases t : TopAt v n j
    · have A := (s j d).trans (mul_le_mul_of_nonneg_left
        (ih (j+1) (by omega) (by omega)) (zero_le_one.trans p))
      rw [← mul_assoc,← pow_succ'] at A
      exact A.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p (tail_strict t d)) u)
    unfold TopAt at t
    push Not at t
    obtain ⟨r,a,w,g⟩ := t
    have m : j < r := a.lt_of_ne (fun e ↦ g.ne (congrArg _ e))
    exact g.le.trans ((ih r w (by omega)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p
        (Finset.card_le_card (tail_subset a))) u))
end Loose
end Tube

end
end MandelbrotArea.Periods.Backward
