module

public import MandelbrotArea.SparseGrowthAlgebra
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
# A contracting scale comparison with a fourth root allowance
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

/-- A term of order n^(1/4) pays for the finitely many starting indices. -/
@[expose] public def profile (A ε : ℝ) (n : ℕ) :=
  A*√(√(n:ℝ)) + ε*√(n:ℝ)

public lemma shrink (l : 16*i ≤ n) :
    4*√(i:ℝ) ≤ √(n:ℝ) ∧ 2*√(√(i:ℝ)) ≤ √(√(n:ℝ)) := by
  have w : (16:ℝ)*i ≤ n := by exact_mod_cast l
  have u : 4*√(i:ℝ) ≤ √(n:ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [w]
  refine ⟨u,?_⟩
  rw [Real.le_sqrt (by positivity) (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [u]

public lemma profile_step (p : 0 ≤ A) (q : 0 < ε) (l : 16*i ≤ n) :
    Real.exp (ε/2*√n) * (Real.exp (profile A ε i))^2 ≤ Real.exp (profile A ε n) := by
  obtain ⟨u,v⟩ := shrink l
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_ofNat]
  unfold profile
  linarith only [mul_le_mul_of_nonneg_left u q.le,mul_le_mul_of_nonneg_left v p]

public lemma profile_tail (A : ℝ) (q : 0 < ε) :
    ∀ᶠ n in atTop, profile A (ε/2) n ≤ ε*√n := by
  have h : Tendsto (fun n : ℕ ↦ √(√(n:ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h.eventually (eventually_ge_atTop (A/(ε/2)))] with n w
  have m := (div_le_iff₀' (half_pos q)).mp w
  change A ≤ ε/2*√(√(n:ℝ)) at m
  have d := mul_le_mul_of_nonneg_right m (Real.sqrt_nonneg (√(n:ℝ)))
  rw [mul_assoc,← sq, Real.sq_sqrt (by positivity)] at d
  unfold profile
  linarith only [d]
end SparseGrowth
end
end MandelbrotArea.Periods
