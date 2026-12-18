module

public import MandelbrotArea.SharpSnap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A quadratic remainder estimate for powers
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

variable {a b c t x y u v w δ M L : ℝ} {i j k d m n e : ℕ}

public lemma tangent (d : ℕ) (p : 0 ≤ x) (q : 0 ≤ y) :
    ((d:ℝ)+1) * x^d * (y-x) ≤ y^(d+1)-x^(d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := mul_le_mul_of_nonneg_left ih q
    have g : 0 ≤ ((d:ℝ)+1)*x^d*(y-x)^2 := by positivity
    push_cast
    simp only [pow_succ] at h ⊢
    linarith only [h,g]

public lemma difference (d : ℕ) (p : 0 ≤ x) (q : 0 ≤ y) (b : 1 ≤ M)
    (h : x ≤ M) (j : y ≤ M) : |y^d-x^d| ≤ (d:ℝ)*M^d*|y-x| := by
  cases d with
  | zero => simp
  | succ d =>
    have a : 0 ≤ M := zero_le_one.trans b
    have l : x^d ≤ M^(d+1) := (pow_le_pow_left₀ p h d).trans (pow_le_pow_right₀ b (by omega))
    have r : y^d ≤ M^(d+1) := (pow_le_pow_left₀ q j d).trans (pow_le_pow_right₀ b (by omega))
    push_cast
    rcases le_total x y with w|w
    · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ p w _)),
        abs_of_nonneg (sub_nonneg.mpr w)]
      linarith only [tangent d q p,
        mul_le_mul_of_nonneg_right r (mul_nonneg (by positivity : 0 ≤ (d:ℝ)+1)
          (sub_nonneg.mpr w))]
    rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ q w _)),
      abs_of_nonpos (sub_nonpos.mpr w)]
    linarith only [tangent d p q,
      mul_le_mul_of_nonneg_right l (mul_nonneg (by positivity : 0 ≤ (d:ℝ)+1)
        (sub_nonneg.mpr w))]

public theorem quadratic (d : ℕ) (p : 0 ≤ x) (q : 0 ≤ y) (b : 1 ≤ M)
    (h : x ≤ M) (j : y ≤ M) :
    |y^(d+1)-x^(d+1)-((d:ℝ)+1)*x^d*(y-x)| ≤
      ((d:ℝ)+1)*d*M^d*(y-x)^2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (tangent d p q))]
  have a := mul_le_mul_of_nonneg_right (difference d p q b h j) (abs_nonneg (y-x))
  rw [← abs_mul] at a
  have f := (le_abs_self _).trans a
  rw [mul_assoc _ |y-x|,← sq,sq_abs] at f
  linarith only [tangent d q p,mul_le_mul_of_nonneg_left f (show 0 ≤ (d:ℝ)+1 by positivity)]

end Single

end
end MandelbrotArea.Sharp
