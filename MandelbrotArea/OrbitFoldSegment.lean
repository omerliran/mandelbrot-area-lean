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
# A growth ceiling valid at every starting point of the critical orbit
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

/-- One exponential bound holds starting at every offset. -/
@[expose] public def Ceiling (c : ℂ) (a : ℝ) :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ i m : ℕ, ‖dyn c (i+m)‖ ≤ B*a^m*‖dyn c i‖

/-- Separation is required only for forward images in the critical orbit.
The exponent and constant may depend on the parameter. -/
@[expose] public def Separated (c : ℂ) (k : ℕ) (δ : ℝ) :=
  ∀ i j : ℕ, i < j → δ*‖critical i c‖^k ≤ ‖critical i c+critical j c‖

@[expose] public def score (c : ℂ) (a : ℝ) (i n : ℕ) := ‖dyn c (i+n)‖/a^n

public lemma next (c : ℂ) (i : ℕ) :
    ‖dyn c (i+1)‖ = 2*‖critical i c‖*‖dyn c i‖ := by
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_ofNat]

public lemma initial (s : InfiniteReturns c) (h : 4 ≤ a) : Ceiling c a := by
  refine ⟨1,le_rfl,fun i m ↦ ?_⟩
  rw [one_mul]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc,next,pow_succ',mul_assoc a]
    exact mul_le_mul (by linarith only [critical_bound s.exceptional_mem.1 (i+m),h])
      ih (norm_nonneg _) (by linarith)

public lemma change (s : InfiniteReturns c) (h : 1 < a) (i n : ℕ) :
    score c a i (n+1) ≤ 4 * score c a i n := by
  have e := zero_lt_one.trans h
  rw [score,score,← Nat.add_assoc,next,pow_succ]
  field_simp
  have z : 2 * ‖critical (i+n) c‖ ≤ 4 * a := by linarith [critical_bound s.exceptional_mem.1 (i+n)]
  nlinarith [mul_le_mul_of_nonneg_right z (norm_nonneg (dyn c (i+n)))]
end OrbitFold
end
end MandelbrotArea.Periods
