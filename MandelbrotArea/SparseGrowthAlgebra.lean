module

public import MandelbrotArea.SparsePoleTail
public import MandelbrotArea.ParameterLossJets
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
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Positive sequences with logarithm below the square root scale
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace SparseGrowth
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Finset (range)
open Pushforward.Rings Renorm.Recurrence SparsePole Surgery.RootFloor
variable {v : ℕ → ℂ} {a t r u : ℝ} {b : ℕ} {I : Finset ℕ}
variable {h N : ℕ} {D W E : ℝ} {f₀ : ℕ → ℝ}

/-- A nonnegative sequence with positive log part of order o(√n). -/
public structure Slow (g : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ g n
  bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, g n ≤ Real.exp (ε*√n)

variable {g : ℕ → ℝ}

public lemma Slow.mono (h : Slow g) (p : ∀ n, 0 ≤ f₀ n) (w : ∀ᶠ n in atTop, f₀ n ≤ g n) :
    Slow f₀ := by
  refine ⟨p,fun ε e ↦ ?_⟩
  filter_upwards [w,h.bound ε e] with n a b
  exact a.trans b

public lemma slow_const (p : 0 ≤ C) : Slow (fun _ ↦ C) := by
  refine ⟨fun _ ↦ p,fun ε e ↦ ?_⟩
  have h : Tendsto (fun n : ℕ ↦ √n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop (C/ε))] with n t
  exact ((div_le_iff₀' e).mp t).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

public lemma Slow.mul (h : Slow f₀) (k : Slow g) :
    Slow (fun n ↦ f₀ n * g n) := by
  refine ⟨fun n ↦ mul_nonneg (h.nonneg _) (k.nonneg _),fun ε e ↦ ?_⟩
  filter_upwards [h.bound _ (half_pos e),k.bound _ (half_pos e)] with n a b
  refine (mul_le_mul a b (k.nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

public lemma Slow.add (h : Slow f₀) (k : Slow g) :
    Slow (fun n ↦ f₀ n + g n) := by
  refine ⟨fun n ↦ add_nonneg (h.nonneg _) (k.nonneg _),fun ε e ↦ ?_⟩
  filter_upwards [h.bound _ (half_pos e),k.bound _ (half_pos e),
    (slow_const (by norm_num : (0:ℝ) ≤ 2)).bound _ (half_pos e)] with n a b d
  refine (add_le_add a b).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right d (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

public lemma Slow.pow (h : Slow g) (i : ℕ) : Slow (fun n ↦ g n ^ i) := by
  induction i with
  | zero => simpa only [pow_zero] using slow_const (C:=1) zero_le_one
  | succ i ih => simpa only [pow_succ] using ih.mul h
end SparseGrowth
end
end MandelbrotArea.Periods
