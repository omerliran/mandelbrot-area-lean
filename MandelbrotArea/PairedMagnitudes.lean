module

public import MandelbrotArea.SignedCoverage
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
# The two weighted gaps between real quadratic preimages
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Distances
variable {x y X Y r s R S m p u M P U A B : ℝ} {j n : ℕ}

/-- The two weights satisfy r (r + s) = s p. Here r is the smaller gap,
s is the increment to the larger one, and p is the gap at the images. -/
public lemma smaller (_a : 0 ≤ r) (b : 0 ≤ R) (v : 0 < s)
    (h : r*(r+s) = s*p) (g : R*(R+S) = S*P) (e : s ≤ S) (d : p ≤ P) : r ≤ R := by
  have u : 0 < S := v.trans_le e
  have w : r ≤ p := by
    apply le_of_mul_le_mul_left _ v
    linarith only [h,sq_nonneg r]
  apply le_of_not_gt
  intro k
  have l := mul_le_mul_of_nonneg_right e (sub_nonneg.mpr w)
  nlinarith only [h,g,l,mul_le_mul_of_nonneg_left d u.le,
    mul_lt_mul_of_pos_left k u,mul_self_lt_mul_self b k]

public lemma scaled (a : 0 ≤ r) (b : 0 ≤ R) (v : 0 < s) (u : 0 ≤ A)
    (h : r*(r+s) = s*p) (g : R*(R+S) = S*P) (e : s ≤ A*S) (d : p ≤ A*P) :
    r ≤ A*R ∧ r+s ≤ A*(R+S) := by
  have l := smaller a (mul_nonneg u b) v h (S:=A*S) (P:=A*P)
    (by linear_combination A^2*g) e d
  exact ⟨l,by linarith only [l,e]⟩

@[expose] public def gap (u x y : ℝ) := u * (x-y)^2
@[expose] public def inc (u x y : ℝ) := 4*u*|x*y|
@[expose] public def lo (u x y : ℝ) := u*(|x|-|y|)^2

public lemma low (a : 0 ≤ x*y) :
    gap u x y = lo u x y ∧ gap u x (-y) = lo u x y + inc u x y := by
  have h : |x| * |y| = x*y := by rw [← abs_mul,abs_of_nonneg a]
  unfold gap lo inc
  rw [abs_mul]
  constructor <;> linarith only [congrArg (u * ·) h,congrArg (u * ·) (sq_abs x),
    congrArg (u * ·) (sq_abs y)]

public lemma high (a : x*y ≤ 0) :
    gap u x y = lo u x y + inc u x y ∧ gap u x (-y) = lo u x y := by
  have h := low (u:=u) (x:=x) (y:=-y) (by rw [mul_neg];exact neg_nonneg.mpr a)
  simpa only [neg_neg,lo,inc,abs_neg,mul_neg] using And.symm h

public lemma pair_identity (t x y u : ℝ) :
    lo (4*|x*y| * u) x y * (lo (4*|x*y| * u) x y + inc (4*|x*y| * u) x y) =
      inc (4*|x*y| * u) x y * gap u (x^2+t) (y^2+t) := by
  have h : (|x|-|y|)^2 * ((|x|-|y|)^2+4*|x*y|) = ((x^2+t)-(y^2+t))^2 := by
    rw [abs_mul,show (|x|-|y|)^2+4*(|x| * |y|) = (|x|+|y|)^2 by ring]
    rw [← mul_pow,show (|x|-|y|)*(|x|+|y|)=|x|^2-|y|^2 by ring,sq_abs,sq_abs]
    ring
  unfold lo inc gap
  linear_combination 16*|x*y|^2*u^2*h

end Distances

end
end MandelbrotArea.Rigidity.Segment
