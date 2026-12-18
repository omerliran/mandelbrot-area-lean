module

public import MandelbrotArea.WindowConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Primitive pairs for points of the doubled subgroup

The denominator is allowed to be zero. In that case the reduced
pair is (1,0) and represents the identity. The other points have
numerator equal to their height.
-/

open Filter OAI.SingleFold OAI.SingleFold.EllipticModel WeierstrassCurve.Affine.Point
open scoped Topology Real

namespace MandelbrotArea.Explicit
noncomputable section

variable {a b d e : ℕ} {X Y : E.Point}

/-- Positive numerator and primitive coordinates. -/
@[expose] public def Base (a b : ℕ) : Prop := 0 < a ∧ a.Coprime b

/-- A projective equality, also valid at infinity. -/
@[expose] public def Line (X : E.Point) (a b : ℕ) : Prop :=
  X.xRep 0*(b:ℚ) = X.xRep 1*(a:ℚ)

@[simp] public lemma line_zero (a b : ℕ) : Line 0 a b ↔ b = 0 := by
  simp [Line]

@[simp] public lemma line_neg (X : E.Point) (a b : ℕ) : Line (-X) a b ↔ Line X a b := by
  simp [Line]

@[simp] public lemma line_finite {x y : ℚ} (h : E.Nonsingular x y) (a b : ℕ) :
    Line (some x y h) a b ↔ x*b = a := by simp [Line]

public lemma Base.unique (p : Base a b) (q : Base d e) (r : a*e = d*b) :
    a=d ∧ b=e := by
  have l := p.2.dvd_of_dvd_mul_right (show a ∣ d*b by rw [← r]; exact dvd_mul_right _ _)
  have u := q.2.dvd_of_dvd_mul_right (show d ∣ a*e by rw [r]; exact dvd_mul_right _ _)
  have i := Nat.dvd_antisymm l u
  subst d
  exact ⟨rfl,(Nat.eq_of_mul_eq_mul_left p.1 r).symm⟩

public lemma Line.unique (p : Base a b) (q : Base d e) (l : Line X a b) (m : Line X d e) :
    a=d ∧ b=e := by
  apply p.unique q
  cases X with
  | zero =>
    rw [← zero_def,line_zero] at l m
    simp [l,m]
  | some x y h =>
    rw [line_finite] at l m
    have t : (a:ℚ)*e = (d:ℚ)*b := by rw [← l,← m]; ring
    exact_mod_cast t

public lemma Line.identify (p : Base a b) (l : Line X a b) (m : Line Y a b) :
    X = Y ∨ X = -Y := by
  apply eq_or_eq_neg_of_xRep_eq_xRep
  have u : (a:ℚ) ≠ 0 := by exact_mod_cast p.1.ne'
  cases X <;> cases Y
  · rfl
  · rw [← zero_def,line_zero] at l
    simp [l,u.symm] at m
  · rw [← zero_def,line_zero] at m
    simp [m,u.symm] at l
  · rw [line_finite] at l m
    have v : (b:ℚ) ≠ 0 := fun h ↦ u (by rw [← l,h,mul_zero])
    rw [xRep_some,xRep_some,mul_right_cancel₀ v (l.trans m.symm)]

open DuplicationBound
variable {x y : ℚ}

public lemma ThreeSquares.base (s : ThreeSquares x) : Base (DuplicationBound.height x) x.den := by
  have p := s.num
  have y : DuplicationBound.height x = x.num.natAbs := by rw [← p.1,Int.natAbs_natCast]
  rw [y]
  exact ⟨by have := x.den_pos; omega,x.reduced⟩

public lemma ThreeSquares.line (s : ThreeSquares x) (h : E.Nonsingular x y) :
    Line (some x y h) (DuplicationBound.height x) x.den := by
  rw [line_finite]
  have k := (div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den:ℚ) ≠ 0)).mp x.num_div_den
  rw [← k,← s.num.1,Int.cast_natCast]

public theorem pair (Q : E.Point) :
    ∃ b, Base (W 2 Q) b ∧ Line ((2:ℕ) • Q) (W 2 Q) b := by
  rw [W]
  obtain l|⟨x,y,h,a,k,_⟩ := double_cases Q
  · rw [l]
    exact ⟨0,show Base 1 0 by simp [Base],(line_zero _ _).mpr rfl⟩
  · rw [a]
    exact ⟨x.den,k.base,k.line h⟩

end
end MandelbrotArea.Explicit
