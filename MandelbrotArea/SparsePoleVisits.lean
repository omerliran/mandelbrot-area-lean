module

public import MandelbrotArea.SparsePoleBound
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
# A finite comparison allowing any fixed number of fast returns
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

public lemma inner_mass (h : (close c n R).card ≤ b) (p : 0 < b)
    (a : ∀ j ∈ close c n R, 8*(b:ℝ) ≤ ‖dyn c (j+1)‖) :
    ∑ j ∈ close c n R, ‖invDyn c (j+1)‖ ≤ 1/8 := by
  have q := Finset.sum_le_card_nsmul (close c n R) (fun j ↦ ‖invDyn c (j+1)‖)
    ((8*(b:ℝ))⁻¹) (by
      intro j x
      rw [invDyn,norm_inv]
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (a j x))
  rw [nsmul_eq_mul] at q
  refine q.trans ((mul_le_mul_of_nonneg_right (show ((close c n R).card:ℝ) ≤ b by
    exact_mod_cast h) (by positivity)).trans ?_)
  exact le_of_eq (by field_simp)

public lemma node_count (s : InfiniteReturns c) (n : ℕ) :
    4 * weights c n ≤ (2:ℝ)^(Rings.depth (n+1)+1) := by
  rw [pow_succ]
  linarith only [Rings.count s n]

public theorem sparse (s : InfiniteReturns c) (z : 0 < R) (l : R ≤ 1)
    (h : (close c n R).card ≤ b) (p : 0 < b)
    (a : ∀ j ∈ close c n R, 8*(b:ℝ) ≤ ‖dyn c (j+1)‖) :
    let k : ℝ := Rings.depth (n+1+1) + (1:ℝ)
    R * ‖dyn c (n+1)‖ ≤ (12*k^4)^(b+1) *
      (2^27*k*((n:ℝ)+1)^2*(‖deriv (critical (n+1)) c‖+1)) := by
  simpa only [Nat.cast_succ] using compare s (Nat.succ_pos _) z l
    (node_count s (n+1)) (Nat.lt_succ_of_le h) (inner_mass h p a)
end SparsePole
end
end MandelbrotArea.Periods
