module

public import MandelbrotArea.SingleFold.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Squares in the coordinates of doubled points

For the curve y² = x³ - 25 x, all three of x and x ± 5 are
squares at a finite doubled point. This eliminates both possible
prime factors of the cancellation in the next duplication formula.
-/

open Filter OAI.SingleFold OAI.SingleFold.EllipticModel WeierstrassCurve.Affine.Point
open scoped Topology Real

namespace MandelbrotArea.Explicit
noncomputable section

variable {x y : ℚ}

public structure ThreeSquares (x : ℚ) : Prop where
  mid : IsSquare x
  lower : IsSquare (x-5)
  upper : IsSquare (x+5)

public lemma three (h : E.Nonsingular x y) (v : y ≠ 0) :
    ThreeSquares ((x^2+25)^2/(4*y^2)) := by
  have e := CurveHeight.E_equation h
  constructor
  · exact ⟨(x^2+25)/(2*y), by field_simp; ring⟩
  · refine ⟨(x^2-10*x-25)/(2*y),?_⟩
    field_simp
    rw [e]; ring
  · refine ⟨(x^2+10*x-25)/(2*y),?_⟩
    field_simp
    rw [e]; ring

public lemma ThreeSquares.integral (h : ThreeSquares x) :
    IsSquare x.num ∧ IsSquare (x.den:ℤ) ∧ IsSquare (x.num-5*x.den) ∧
      IsSquare (x.num+5*x.den) := by
  obtain ⟨r,hr⟩ := h.mid
  rw [← sq] at hr
  have a : IsSquare x.num := by rw [hr,Rat.num_pow]; exact ⟨_,sq _⟩
  have b : IsSquare (x.den:ℤ) := by rw [hr,Rat.den_pow]; push_cast; exact ⟨_,sq _⟩
  have d : IsSquare (x.den:ℚ) := by
    have t := Rat.isSquare_intCast_iff.mpr b
    simpa using t
  have p : (x.num:ℚ) = x*x.den := (div_eq_iff (by exact_mod_cast x.den_ne_zero :
    (x.den:ℚ) ≠ 0)).mp x.num_div_den
  refine ⟨a,b,Rat.isSquare_intCast_iff.mp ?_,Rat.isSquare_intCast_iff.mp ?_⟩
  · push_cast
    rw [p,← sub_mul]
    exact h.lower.mul d
  · push_cast
    rw [p,← add_mul]
    exact h.upper.mul d

private lemma residue {a : ℤ} (s : IsSquare a) : a % 4 = 0 ∨ a % 4 = 1 := by
  obtain ⟨b,rfl⟩ := s
  rw [Int.mul_emod]
  have p : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases p with l|l|l|l <;> rw [l] <;> norm_num

private lemma fives {a : ℤ} (s : IsSquare a) (p : 5 ∣ a) : 25 ∣ a := by
  obtain ⟨b,rfl⟩ := s
  have h : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have u : 5 ∣ b := (h.dvd_or_dvd p).elim id id
  exact mul_dvd_mul u u

public lemma ThreeSquares.reduced (h : ThreeSquares x) :
    ¬ 2 ∣ x.num^2+25*(x.den:ℤ)^2 ∧ ¬ 5 ∣ x.num^2+25*(x.den:ℤ)^2 := by
  obtain ⟨a,b,c,d⟩ := h.integral
  have u : (x.den:ℤ)%4 = 0 := by
    have := residue a
    have := residue b
    have := residue c
    have := residue d
    omega
  constructor
  · intro t
    have q : Prime (2:ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    have w : (2:ℤ) ∣ x.den := by omega
    have v := q.dvd_of_dvd_pow ((dvd_add_left (dvd_mul_of_dvd_right
      (dvd_pow w (by decide : 2 ≠ 0)) 25)).mp t)
    exact (q.not_isUnit (x.isCoprime_num_den.isUnit_of_dvd' v w))
  · intro t
    have q : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    have v : (5:ℤ) ∣ x.num := q.dvd_of_dvd_pow ((dvd_add_left (dvd_mul_of_dvd_left
      (by decide : (5:ℤ) ∣ 25) ((x.den:ℤ)^2))).mp t)
    have u₁ := fives a v
    have u₂ := fives c (by omega)
    exact q.not_isUnit (x.isCoprime_num_den.isUnit_of_dvd' v (by omega))

public theorem ThreeSquares.coprime (h : ThreeSquares x) :
    IsCoprime ((x.num^2+25*(x.den:ℤ)^2)^2) (6250000:ℤ) := by
  have u : IsCoprime (2:ℤ) (x.num^2+25*(x.den:ℤ)^2) :=
    Int.isCoprime_iff_nat_coprime.mpr ((Nat.prime_two.coprime_iff_not_dvd).mpr
      (fun t ↦ h.reduced.1 (Int.natAbs_dvd_natAbs.mp t)))
  have v : IsCoprime (5:ℤ) (x.num^2+25*(x.den:ℤ)^2) :=
    Int.isCoprime_iff_nat_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd (by norm_num :
      Nat.Prime 5)).mpr (fun t ↦ h.reduced.2 (Int.natAbs_dvd_natAbs.mp t)))
  rw [show (6250000:ℤ) = 2^4*5^8 by norm_num]
  exact ((u.pow_left.mul_left v.pow_left).symm).pow_left

end
end MandelbrotArea.Explicit
