module

public import MandelbrotArea.DoubledOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Four square tests for the valid height pairs

Together with normalization these are equivalent to membership in
the explicit sequence of numerator and denominator pairs at positive index.
-/

open Filter OAI.SingleFold OAI.SingleFold.EllipticModel WeierstrassCurve.Affine.Point
open scoped Topology Real

namespace MandelbrotArea.Explicit
noncomputable section

variable {a b j : ℕ}

@[expose] public def Accept (a b : ℕ) : Prop :=
  Base a b ∧ 0 < b ∧ IsSquare a ∧ IsSquare b ∧
    (∃ t : ℕ, 5*b+t*t = a) ∧ IsSquare (a+5*b)

public lemma accepted (p : 1 ≤ j) : Accept (seq j) (den j) := by
  obtain ⟨x,y,s,t,k⟩ := pt_finite p
  refine ⟨(present j).1,den_pos p,?_⟩
  rw [seq_pt,den,t]
  change IsSquare (DuplicationBound.height x) ∧ IsSquare x.den ∧
    (∃ v : ℕ, 5*x.den+v*v = DuplicationBound.height x) ∧
      IsSquare (DuplicationBound.height x+5*x.den)
  obtain ⟨a,b,c,d⟩ := k.integral
  rw [← k.num.1] at a c d
  refine ⟨Int.isSquare_natCast_iff.mp a,Int.isSquare_natCast_iff.mp b,?_,
    Int.isSquare_natCast_iff.mp (by push_cast; exact d)⟩
  have l : 5*x.den ≤ DuplicationBound.height x := by
    have := k.num; omega
  have q : IsSquare (DuplicationBound.height x - 5*x.den) := by
    apply Int.isSquare_natCast_iff.mp
    rw [Nat.cast_sub l]
    push_cast
    exact c
  obtain ⟨t,e⟩ := q
  exact ⟨t,by omega⟩

public lemma Accept.triple (v : Accept a b) : ThreeSquares ((a:ℚ)/b) := by
  obtain ⟨_,g,p,q,⟨t,u⟩,h⟩ := v
  have r := Rat.isSquare_natCast_iff.mpr q
  have e : (a:ℚ) = 5*b+t*t := by exact_mod_cast u.symm
  have m : (b:ℚ) ≠ 0 := by exact_mod_cast g.ne'
  refine ⟨(Rat.isSquare_natCast_iff.mpr p).div r,?_,?_⟩
  · rw [div_sub' m,mul_comm (b:ℚ) 5,e,add_sub_cancel_left]
    exact (show IsSquare ((t:ℚ)*t) from ⟨t,rfl⟩).div r
  · have f := (Rat.isSquare_natCast_iff.mpr h).div r
    push_cast at f
    rw [show (a:ℚ)/b+5 = (a+5*b)/b by field_simp]
    exact f

public lemma ThreeSquares.exists_double {x : ℚ} (s : ThreeSquares x) :
    ∃ Q : E.Point, ∃ y, ∃ p : E.Nonsingular x y, (2:ℕ) • Q = some x y p := by
  have e := (s.mid.mul s.lower).mul s.upper
  obtain ⟨y,u⟩ := e
  have g : y^2 = x^3-25*x := by nlinarith only [u]
  have p : E.Nonsingular x y := E.equation_iff_nonsingular.mp (by
    simpa [WeierstrassCurve.Affine.equation_iff,E,CurveHeight.E,sub_eq_add_neg] using g)
  obtain ⟨Q,h⟩ := Descent.exists_half_of_squares p s.mid s.lower s.upper
  exact ⟨Q,y,p,h⟩

public lemma Accept.member (h : Accept a b) :
    ∃ j, 1 ≤ j ∧ a=seq j ∧ b=den j := by
  obtain ⟨Q,y,p,u⟩ := h.triple.exists_double
  have v : Line ((2:ℕ) • Q) a b := by
    rw [u,line_finite]
    exact div_mul_cancel₀ _ (by exact_mod_cast h.2.1.ne')
  obtain ⟨k,w⟩ := covers Q
  have m : Line (pt k) a b := by
    rcases w with e|e
    · rwa [e] at v
    · rwa [e,line_neg] at v
  refine ⟨k,?_,Line.unique h.1 (present k).1 m (present k).2⟩
  by_contra! l
  rw [show k=0 by omega,pt_zero,line_zero] at m
  exact h.2.1.ne' m

public theorem accepted_iff (a b : ℕ) :
    Accept a b ↔ ∃ j, 1 ≤ j ∧ a=seq j ∧ b=den j :=
  ⟨Accept.member,by rintro ⟨_,p,rfl,rfl⟩; exact accepted p⟩

end
end MandelbrotArea.Explicit
