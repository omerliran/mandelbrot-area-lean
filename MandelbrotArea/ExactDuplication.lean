module

public import MandelbrotArea.DoubleSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Height growth with no cancellation

At every finite doubled point the numerator is the larger entry.
An additional doubling multiplies the logarithmic height by four
up to an error between zero and log 4.
-/

open Filter OAI.SingleFold OAI.SingleFold.EllipticModel WeierstrassCurve.Affine.Point
open scoped Topology Real

namespace MandelbrotArea.Explicit
noncomputable section

open DuplicationBound

variable {x y : ℚ}

public theorem ThreeSquares.num (h : ThreeSquares x) :
    (height x:ℤ) = x.num ∧ 5*(x.den:ℤ) ≤ x.num := by
  have a := h.integral.2.2.1.nonneg
  have b : (5:ℤ)*x.den ≤ x.num := by omega
  have k : 0 ≤ x.num := by omega
  have t : (x.num.natAbs:ℤ) = x.num := Int.natAbs_of_nonneg k
  have p : x.den ≤ x.num.natAbs := by omega
  exact ⟨by rw [height,max_eq_left p,t],b⟩

public theorem ThreeSquares.gt (h : ThreeSquares x) : 5 < x := by
  have l : 0 ≤ x-5 := h.lower.nonneg
  have n : x ≠ 5 := by
    intro e
    exact Descent.not_isSquare_prime 5 (by norm_num) (by simpa [e] using h.mid)
  exact lt_of_le_of_ne (by linarith) n.symm

public lemma ThreeSquares.next (h : ThreeSquares x) (p : E.Nonsingular x y) :
    ThreeSquares (dupX x) := by
  have e := CurveHeight.E_equation p
  have a : 0 < x := by linarith [h.gt]
  have b : 0 < x^2-25 := by nlinarith [h.gt]
  have u : 4*x*(x^2-25) = 4*y^2 := by linear_combination -4*e
  have v : y ≠ 0 := fun t ↦ by
    have l := mul_pos (mul_pos (show (0:ℚ) < 4 by norm_num) a) b
    rw [u,t] at l
    norm_num at l
  rw [dupX,u]
  exact three p v

public theorem ThreeSquares.dup_num (h : ThreeSquares x) (p : E.Nonsingular x y) :
    (height (dupX x):ℤ) = (x.num^2+25*(x.den:ℤ)^2)^2 := by
  let a := x.num
  let b := (x.den:ℤ)
  let N := (a^2+25*b^2)^2
  let D := 4*a*b*(a^2-25*b^2)
  have u : (5:ℚ)*x.den < x.num := (lt_div_iff₀ (by exact_mod_cast x.den_pos :
    (0:ℚ) < x.den)).mp (x.num_div_den.symm ▸ h.gt : 5 < (x.num:ℚ) / x.den)
  have v : 5*b < a := by exact_mod_cast u
  have w : 0 < b := by dsimp [b]; exact_mod_cast x.den_pos
  have s : 0 < a := by linarith
  have td : 0 < a^2-25*b^2 := by nlinarith
  have ne : D ≠ 0 := (show 0 < D by dsimp [D]; positivity).ne'
  have f : dupX x = Rat.divInt N D := by
    rw [Rat.divInt_eq_div]
    exact dupX_fraction x
  obtain ⟨c,cn,cd⟩ := Rat.num_den_mk ne f
  have n : c ∣ N := ⟨_,cn⟩
  have g := common_divisor_bound a b c x.isCoprime_num_den n ⟨_,cd⟩
  have z := Int.isUnit_iff.mp (h.coprime.isUnit_of_dvd' n g)
  have l : 0 < D := by dsimp [D]; positivity
  have i : c = 1 := z.resolve_right fun y ↦ by rw [cd,y] at l; omega
  rw [i,one_mul] at cn
  rw [(h.next p).num.1]
  exact cn.symm

public theorem ThreeSquares.height (h : ThreeSquares x) (p : E.Nonsingular x y) :
    DuplicationBound.height x ^ 4 ≤ DuplicationBound.height (dupX x) ∧
      DuplicationBound.height (dupX x) ≤ 4 * DuplicationBound.height x ^ 4 := by
  have l := h.num.2
  have u : x.num^2+25*(x.den:ℤ)^2 ≤ 2*x.num^2 := by
    nlinarith [Int.natCast_nonneg x.den]
  have d : x.num^2 ≤ x.num^2+25*(x.den:ℤ)^2 := by nlinarith
  rw [← Int.ofNat_le,← Int.ofNat_le (m:=DuplicationBound.height (dupX x))]
  push_cast
  rw [h.num.1,h.dup_num p]
  constructor
  · linarith only [pow_le_pow_left₀ (sq_nonneg _) d 2]
  · linarith only [pow_le_pow_left₀ (by positivity) u 2]

end
end MandelbrotArea.Explicit
