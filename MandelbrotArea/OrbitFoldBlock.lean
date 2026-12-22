module

public import MandelbrotArea.OrbitFoldRecord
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
# Sparse records force uniform exponential bounds
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace OrbitFold
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}

public lemma first (h : ∀ i, f₀ (i+1) ≤ 4*f₀ i) (n : ℕ) :
    f₀ n ≤ 4^n*f₀ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (h n).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

public theorem bound (h : ∀ i, f₀ (i+1) ≤ 4*f₀ i)
    (w : 0 ≤ f₀ 0) (u : 1 < v) (P : 0 < p) (b : (4:ℝ)^M₀ ≤ v^p)
    (t : ∀ m ≥ H₀, (records f₀ m (m+p)).card ≤ M₀) (n : ℕ) :
    f₀ n ≤ 4^(H₀+p)*v^n*f₀ 0 := by
  have V := zero_lt_one.trans u
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases a : n ≤ H₀+p
    · exact (first h n).trans (mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) a).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ u.le))) w)
    have g : n-p+p=n := by omega
    have k := t (n-p) (by omega)
    rw [g] at k
    have j : (4:ℝ)^(records f₀ (n-p) n).card ≤ v^p :=
      (pow_le_pow_right₀ (by norm_num) k).trans b
    have e (i : ℕ) (hi : i ≤ n-p) : f₀ i ≤ 4^(H₀+p)*v^(n-p)*f₀ 0 :=
      (ih i (by omega)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u.le hi) (by positivity)) w)
    apply (record_le h e (Nat.sub_le n p) n le_rfl).trans
    apply (mul_le_mul_of_nonneg_right j (by positivity : 0 ≤ 4^(H₀+p)*v^(n-p)*f₀ 0)).trans_eq
    rw [← mul_assoc,mul_left_comm _ ((4:ℝ)^_),← pow_add,Nat.add_comm p,g]
end OrbitFold
end
end MandelbrotArea.Periods
