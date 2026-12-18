module

public import MandelbrotArea.DiametricBalance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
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
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Using a smaller disk at the nearer visit
-/
open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section

namespace Diametric

open Real Doubling RealBounds Expansion
variable {x y t b a c d u v s r R L U A B : ℝ} {z w D : ℂ} {n q i j m : ℕ} {f g : ℂ → ℂ}

public theorem segment_closed (s : NoShort c n) (h : i < n)
    (p : 0 < r) (u : r ≤ R)
    (l : ∀ j < n-i, R ≤ dist (critical j c) (critical n c)) :
    r*R*‖dyn c i‖ ≤
      (R+r)*(dist (critical i c) (critical n c)+r)*‖dyn c n‖ := by
  let G (b : ℝ) :=
    (R+b)*(dist (critical i c) (critical n c)+b)*‖dyn c n‖ - b*R*‖dyn c i‖
  have a : ContinuousAt G r := by unfold G;fun_prop
  apply sub_nonneg.mp
  apply ge_of_tendsto (a.continuousWithinAt (s:=Iio r))
  filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds p).filter_mono
    nhdsWithin_le_nhds] with t d y
  exact sub_nonneg.mpr (segment s h y (lt_of_lt_of_le d u) l)

public theorem near_visit (s : NoShort c n) (h : i < n)
    (p : 0 < x) (d : x ≤ 1) (u : 0 < R)
    (v : dist (critical i c) (critical n c) = R*x^2)
    (l : ∀ j < n-i, R ≤ dist (critical j c) (critical n c)) :
    ‖dyn c i‖ ≤ (1+x)^2*‖dyn c n‖ := by
  have k := segment_closed s h (mul_pos u p) (mul_le_of_le_one_right u.le d) l
  rw [v] at k
  apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos u p) u)).mp
  linarith only [k]

public theorem far_visit (s : NoShort c n) (h : i < n)
    (p : 0 < x) (u : 0 < R)
    (v : dist (critical i c) (critical n c) = R)
    (l : ∀ j < n-i, R*x^2 ≤ dist (critical j c) (critical n c)) :
    ‖dyn c i‖ ≤ (2*(1+x^2)/x^2)*‖dyn c n‖ := by
  have k := segment_closed s h (r:=R*x^2) (by positivity) le_rfl l
  rw [v] at k
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < R^2*x^2)).mp
  linarith only [k]

public lemma growth (_p : 0 < x) (l : 0 ≤ y) (b : 0 ≤ r) (k : 0 ≤ t)
    (h : 1 ≤ y^28*r^13) (a : x^28*t^13 < 1) (d : r ≤ R*t)
    (u : 0 < v) (w : 0 < s) (q : R^13*v^28 ≤ s^28) :
    x*v < y*s := by
  have f := pow_le_pow_left₀ b d 13
  rw [mul_pow] at f
  have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f
    (show 0 ≤ y^28 by positivity)) (show 0 ≤ v^28 by positivity)
  have j := mul_le_mul_of_nonneg_left q (show 0 ≤ y^28*t^13 by positivity)
  have m : x^28*t^13 < y^28*r^13 := a.trans_le h
  have z := mul_lt_mul_of_pos_right m (show 0 < v^28 by positivity)
  have g : (x*v)^28 * t^13 < (y*s)^28 * t^13 := by
    rw [mul_pow,mul_pow]
    linarith only [e,j,z]
  exact lt_of_pow_lt_pow_left₀ 28 (by positivity) (lt_of_mul_lt_mul_right g (by positivity))

end Diametric

end
end MandelbrotArea.Periods.Renorm.Visits
