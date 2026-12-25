module

public import MandelbrotArea.SparsePoleSignal
public import MandelbrotArea.SparsePoleAnnulus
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

/-!
# A scale-dependent comparison of dynamical and parameter derivatives
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace SparsePole
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Finset (range)
open Pushforward Pushforward.Rings Renorm.Recurrence
variable {v : ℕ → ℂ} {a t r u : ℝ} {b : ℕ} {I : Finset ℕ}

public lemma frame_bound (s : InfiniteReturns c) (p : 0 < k) (v : 0 < r)
    (q : Clear c n k r) (l : R ≤ 1)
    (u : 6*(k:ℝ)^3*r ≤ R) (w : 4 * weights c (n+1) ≤ (2:ℝ)^k)
    (a : ∑ j ∈ close c n R, ‖invDyn c (j+1)‖ ≤ 1/8) :
    r * ‖dyn c (n+1)‖ ≤ 2^27*k*((n:ℝ)+1)^2*(‖deriv (critical (n+1)) c‖+1) := by
  rcases le_total 6 (‖dyn c (n+1)‖*r) with h|h
  · have f := mul_le_mul_of_nonneg_right (frame_estimate s p v h q l u w a)
      (norm_nonneg (dyn c (n+1)))
    rwa [mul_assoc _ (Rings.error c (n+1)),error_identity s] at f
  rw [mul_comm r]
  refine h.trans (?_ : (6:ℝ) ≤ _)
  have x : (1:ℝ) ≤ k := by exact_mod_cast p
  have y : (1:ℝ) ≤ (n:ℝ)+1 := by simp
  exact (show (6:ℝ) ≤ 2^27 by norm_num).trans
    ((le_mul_of_one_le_right (by norm_num) x).trans
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ y)).trans
        (le_mul_of_one_le_right (by positivity) (by simp))))

public theorem compare (s : InfiniteReturns c) (p : 0 < k) (z : 0 < R) (l : R ≤ 1)
    (w : 4 * weights c (n+1) ≤ (2:ℝ)^k) (d : (close c n R).card < b)
    (a : ∑ j ∈ close c n R, ‖invDyn c (j+1)‖ ≤ 1/8) :
    R * ‖dyn c (n+1)‖ ≤ (12*(k:ℝ)^4)^b *
      (2^27*k*((n:ℝ)+1)^2*(‖deriv (critical (n+1)) c‖+1)) := by
  obtain ⟨r,v,u,y,q⟩ := annulus p z d
  refine (mul_le_mul_of_nonneg_right y (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (frame_bound s p v q l u w a) (by positivity)
end SparsePole
end
end MandelbrotArea.Periods
