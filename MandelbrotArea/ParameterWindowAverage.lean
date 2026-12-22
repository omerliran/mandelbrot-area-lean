module

public import MandelbrotArea.ParameterWindowHardy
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
# Partial sums of cubic means have a uniform bound
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Window
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

open Punctures.Contacts
open Finset (range)
variable {a b : ℕ → ℝ}

public theorem hardy (h : ∀ i, 0 ≤ b i) (s : Summable (fun i ↦ b i^3)) :
    Summable (fun n : ℕ ↦ ((∑ i ∈ range n, b i)/(n:ℝ))^3) := by
  let S n := ∑ i ∈ range n, b i
  let E (n : ℕ) := S n^3 / ((n:ℝ)+1)^2
  have t (n) : 0 ≤ S n := Finset.sum_nonneg (fun _ _ ↦ h _)
  have z (n) : (S (n+1)/((n+1:ℕ):ℝ))^3 ≤
      256*b n^3+4*(E n-E (n+1)) := by
    rw [show E (n+1)=S (n+1)^3 / (((n+1:ℕ):ℝ)+1)^2 by rfl,
      show S (n+1)=S n+b n from Finset.sum_range_succ b n,Nat.cast_succ]
    exact step (t n) (h n) (by simp)
  apply (summable_nat_add_iff 1).mp
  apply summable_of_sum_range_le (c:=256*∑' i, b i^3)
    (fun n ↦ pow_nonneg (div_nonneg (t _) (by positivity)) _)
  intro n
  apply (Finset.sum_le_sum (s:=range n) (fun i _ ↦ z i)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_range_sub',
    show E 0=0 by simp [E,S]]
  have y : 0 ≤ E n := div_nonneg (pow_nonneg (t n) 3) (sq_nonneg _)
  linarith only [y,s.sum_le_tsum (range n) (fun i _ ↦ pow_nonneg (h i) 3)]
end Window
end
end MandelbrotArea.Periods
