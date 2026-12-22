module

public import MandelbrotArea.ParameterLossBase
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
# From incremental errors to global growth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Loss
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

open Punctures.Contacts
open Finset (range)
variable {a b : ℕ → ℝ}
variable {S : ℕ → Set ℂ} {t u : ℝ}
open Window (size depth)

public theorem telescope (hL : 0 < L) (hb : Summable b) (bp : ∀ i, 0 ≤ b i)
    (h : ∀ i ≥ m, a (i+1) ≤ a i + 2*(1/(L*√(i+1))) + √(i+1)*b i)
    (t : m ≤ n) :
    a n ≤ a m + 4/L*√n + √n * ∑' i, b (i+m) := by
  have u (i : ℕ) (hi : i ∈ Finset.Ico m n) :
      a (i+1) - a i ≤ 4/L*(√((i+1:ℕ):ℝ)-√i) + √n * b i := by
    obtain ⟨im,il⟩ := Finset.mem_Ico.mp hi
    have c : √((i+1:ℕ):ℝ) ≤ √n := Real.sqrt_le_sqrt (by exact_mod_cast il)
    rw [Nat.cast_succ] at c ⊢
    linarith only [diff hL i,h i im,mul_le_mul_of_nonneg_right c (bp i)]
  have r := Finset.sum_le_sum u
  rw [Finset.sum_Ico_sub a t,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_Ico_sub (fun i : ℕ ↦ √(i:ℝ)) t] at r
  linarith only [r,mul_le_mul_of_nonneg_left (shift_bound (m:=m) (n:=n) hb bp)
    (Real.sqrt_nonneg n), show (0:ℝ) ≤ 4/L*√m by positivity]
end Loss
end
end MandelbrotArea.Periods
