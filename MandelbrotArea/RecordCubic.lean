module

public import MandelbrotArea.RecordTurn
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An inequality controlling two consecutive sign changes
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Records
variable {n j l m r : ℕ} {X U V : ℕ → ℝ}

variable {s x y b u : ℝ}


/-- The sharp one-variable inequality follows by factoring the difference
as a square times a linear factor in the squared coordinate. -/
public lemma cube_square (p : 0 ≤ s) (d : x^2 ≤ s) :
    27 * (x*(s-x^2))^2 ≤ 4*s^3 := by
  linarith only [mul_nonneg (sq_nonneg (s-3*x^2)) (show 0 ≤ 4*s-3*x^2 by linarith)]

public lemma cube_shift (p : 11/8 ≤ s) (d : s ≤ 2) (e : y^2 = s+x)
    (a : 0 ≤ x) (h : x^2 ≤ s) : 8*x*(s-x^2) ≤ 3*s*|y| := by
  have m : 0 ≤ s := by linarith
  have v : 1 ≤ |y| := by nlinarith [sq_abs y,abs_nonneg y]
  rcases le_or_gt x (s/8) with k|k
  · nlinarith only [k,a,d,m,
      mul_nonneg m (sub_nonneg.mpr v),mul_nonneg a (sq_nonneg x),
      mul_le_mul_of_nonneg_left k m,mul_le_mul_of_nonneg_left d m]
  have z : 3*s*|y| ≥ 0 := by positivity
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ z)
  have u := mul_le_mul_of_nonneg_left k.le (sq_nonneg s)
  linarith only [cube_square m h,u,pow_nonneg m 3,
    congrArg (fun t : ℝ ↦ s^2*t) ((sq_abs y).trans e)]

end Records

end
end MandelbrotArea.Rigidity.Segment
