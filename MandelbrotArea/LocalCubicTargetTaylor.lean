module

public import MandelbrotArea.LocalCubicTargetPeriod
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

/-!
# An almost identity map on a disk around a weak visit
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Target
variable {w : ℕ → ℝ}

public lemma linear_error (b : 1 ≤ B) (p : 0 < r) (v : 8192*B*r ≤ R)
    (t : Backward.Inverse c y x k R)
    (d : 16*B*‖mulAt c x k-1‖ ≤ 1) (l : dist z x ≤ 3*r) :
    64*B*‖(quad c)^[k] z-y-mulAt c x k*(z-x)‖ ≤ 9*r := by
  have u := one_pos.trans_le b
  have a : ‖mulAt c x k‖ ≤ 2 := by
    have g := norm_sub_norm_le (mulAt c x k) 1
    rw [norm_one] at g
    linarith only [g,d,mul_le_mul_of_nonneg_right b (norm_nonneg (mulAt c x k-1))]
  have e : dist z x < R/8 := by
    linarith only [v,l,p,mul_le_mul_of_nonneg_right b p.le]
  have m := Gap.Rotor.approximation t a e
  apply le_of_mul_le_mul_left _ p
  linarith only [m,pow_le_pow_left₀ dist_nonneg l 2,
    mul_le_mul_of_nonneg_right v (norm_nonneg ((quad c)^[k] z-y-mulAt c x k*(z-x)))]

public lemma motion_bound (b : 1 ≤ B) (p : 0 < r) (v : 8192*B*r ≤ R)
    (t : Backward.Inverse c y x k R)
    (d : 16*B*‖mulAt c x k-1‖ ≤ 1) (e : 8*B*dist x y ≤ r) (l : dist z x ≤ 3*r) :
    2*B*dist ((quad c)^[k] z) z ≤ r := by
  let F := (quad c)^[k] z
  let a := mulAt c x k
  have q := one_pos.trans_le b
  have w : F-z = (F-y-a*(z-x))+(a-1)*(z-x)+(y-x) := by ring
  have m : ‖F-z‖ ≤ ‖F-y-a*(z-x)‖+‖a-1‖*dist z x+dist x y := by
    rw [w,dist_eq_norm,dist_comm x y,dist_eq_norm,← norm_mul]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have g := linear_error b p v t d l
  rw [dist_eq_norm]
  change 2*B*‖F-z‖ ≤ r
  change 64*B*‖F-y-a*(z-x)‖ ≤ 9*r at g
  change 16*B*‖a-1‖ ≤ 1 at d
  linarith only [mul_le_mul_of_nonneg_left m q.le,g,e,p,
    mul_le_mul d l dist_nonneg zero_le_one]

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
