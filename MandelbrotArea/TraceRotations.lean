module

public import MandelbrotArea.CircleEnergy
public import MandelbrotArea.PowerSpikes
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Analytic.OfScalars
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Comparison on circles at return times

The logarithmic difference between a point and its rotation is an
absolutely convergent series even on the closed disk. Its exponential
relates the moduli of the determinants at the two points.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm
variable {t u : ℂ} {r R B : ℝ}

variable {U V : Set ℂ}

@[expose] public def rotationCost (c : ℂ) (q n : ℕ) :=
  if q ∣ n then 0 else ‖trace n c‖ / n

@[expose] public def rotationTerm (c z t : ℂ) (n : ℕ) :=
  z^n * (trace n c / n) - (t*z)^n * (trace n c / n)

public lemma rotation_bound (a : ‖z‖ ≤ 1) (b : ‖t‖ = 1) (h : t^q = 1) (n : ℕ) :
    ‖rotationTerm c z t n‖ ≤ 2 * rotationCost c q n := by
  rw [rotationTerm,rotationCost]
  split_ifs with d
  · obtain ⟨m,rfl⟩ := d
    simp [mul_pow,pow_mul,h]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_mul,b,one_mul,norm_div,
    Complex.norm_natCast,two_mul]
  exact add_le_add (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) a))
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) a))

public lemma rotation_converges (s : InfiniteReturns c) (v : Level c q U V)
    (a : ‖z‖ ≤ 1) (b : ‖t‖ = 1) (h : t^q = 1) :
    Summable (rotationTerm c z t) :=
  ((off_multiples s v).mul_left 2).of_norm_bounded (rotation_bound a b h)

public theorem rotated_log (s : InfiniteReturns c) (v : Level c q U V)
    (a : ‖z‖ < 1) (b : ‖t‖ = 1) (h : t^q = 1) :
    ‖logarithm c z - logarithm c (t*z)‖ ≤ 2 * ∑' n, rotationCost c q n := by
  have d := (log_series s).2.2
  have u : HasSum (rotationTerm c z t) (logarithm c z - logarithm c (t*z)) :=
    (d z (mem_ball_zero_iff.mpr a)).sub
      (d _ (mem_ball_zero_iff.mpr (by rwa [norm_mul,b,one_mul])))
  have j := ((off_multiples s v).mul_left 2)
  rw [← u.tsum_eq,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm u.summable.norm).trans
    (u.summable.norm.tsum_le_tsum (rotation_bound a.le b h) j)

public theorem rotated_det (s : InfiniteReturns c) (v : Level c q U V)
    (a : ‖z‖ < 1) (b : ‖t‖ = 1) (h : t^q = 1) :
    ‖determinant c z‖ ≤
      Real.exp (2 * ∑' n, rotationCost c q n) * ‖determinant c (t*z)‖ := by
  have u := (log_series s).2.1
  rw [u _ (mem_ball_zero_iff.mpr a),u _ (mem_ball_zero_iff.mpr (by rwa [norm_mul,b,one_mul])),
    Complex.norm_exp,Complex.norm_exp,← Real.exp_add,Real.exp_le_exp,← sub_le_iff_le_add,
    ← Complex.sub_re]
  exact (Complex.re_le_norm _).trans (rotated_log s v a b h)

end
end MandelbrotArea.Periods.Susceptibility
