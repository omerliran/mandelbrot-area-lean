module

public import MandelbrotArea.HeightPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Enumerating the doubled subgroup up to sign

The nonnegative integer index is unique already from the height.
At positive index the paired denominator is positive, and the next
doubling requires only a polynomial in the two integers.
-/

open Filter OAI.SingleFold OAI.SingleFold.EllipticModel WeierstrassCurve.Affine.Point
open scoped Topology Real

namespace MandelbrotArea.Explicit
noncomputable section

open ValuationRank (G)

@[expose] public def pt (j : ℕ) : E.Point := (2:ℕ) • (j • G)

@[expose] public def denom : E.Point → ℕ
  | zero => 0
  | .some x _ _ => x.den

@[expose] public def den (j : ℕ) := denom (pt j)

variable {j k a b : ℕ} {X : E.Point}

@[simp] public lemma pt_zero : pt 0 = 0 := by simp [pt]

@[simp] public lemma pt_one : pt 1 = (2:ℕ) • G := by simp [pt]

public lemma pt_step (j : ℕ) : pt (j+1) = pt j + pt 1 := by
  rw [pt_one,pt,pt,add_nsmul,one_smul,nsmul_add]

public lemma pt_prev (h : 1 ≤ j) : pt (j-1) = pt j - pt 1 :=
  eq_sub_iff_add_eq.mpr ((pt_step _).symm.trans (by rw [Nat.sub_add_cancel h]))

public lemma twice_index (j : ℕ) : pt (2*j) = (2:ℕ) • pt j := by rw [pt,pt,mul_smul]

public lemma seq_pt (j : ℕ) : seq j = Hx (pt j) := rfl

public lemma seq_zero : seq 0 = 1 := by rw [seq_pt,pt_zero]; rfl

public lemma pt_ne (h : 1 ≤ j) : pt j ≠ 0 := by
  intro l
  have v := seq_strict (show 0 < j from h)
  rw [seq_zero,seq_pt,l] at v
  exact lt_irrefl 1 v

public theorem covers (Q : E.Point) :
    ∃ k, (2:ℕ) • Q = pt k ∨ (2:ℕ) • Q = -pt k := by
  obtain ⟨T,i,l,⟨f⟩⟩ := CurveRank.rank_one
  let k := (index f Q).natAbs
  have z : (index f (k • G)).natAbs = (index f Q).natAbs := by
    rw [idx_smul,primitive,mul_one]
  have e {A B : E.Point} (p : index f A = index f B) :
      (2:ℕ) • A = (2:ℕ) • B := by
    conv_lhs => rw [normal_form f A,point_split,nsmul_add,double_torsion,add_zero]
    conv_rhs => rw [normal_form f B,point_split,nsmul_add,double_torsion,add_zero]
    rw [p]
  refine ⟨k,?_⟩
  rcases (show index f (k • G) = index f Q ∨ index f (k • G) = -(index f Q) by
    omega) with t|t
  · exact Or.inl (e t.symm)
  · right
    rw [pt,← neg_nsmul]
    exact e (by rw [index_neg,t,neg_neg])

public theorem present (j : ℕ) : Base (seq j) (den j) ∧ Line (pt j) (seq j) (den j) := by
  rw [seq_pt,den,pt]
  obtain l|⟨x,y,h,a,k,_⟩ := double_cases (j • G)
  · rw [l]
    exact ⟨show Base 1 0 by simp [Base],(line_zero _ _).mpr rfl⟩
  · rw [a]
    exact ⟨k.base,k.line h⟩

public lemma den_pos (h : 1 ≤ j) : 0 < den j :=
  Nat.pos_of_ne_zero (fun y ↦ by
    have t := (present j).2
    rw [y] at t
    have v := Line.identify (y ▸ (present j).1) t ((line_zero _ _).mpr rfl)
    apply pt_ne h
    simpa using v)

public lemma pt_finite (h : 1 ≤ j) :
    ∃ x y, ∃ s : E.Nonsingular x y, pt j = some x y s ∧ ThreeSquares x := by
  obtain l|⟨x,y,s,a,b,_⟩ := double_cases (j • G)
  · exact (pt_ne h l).elim
  · exact ⟨_,_,s,a,b⟩

public lemma seq_double (h : 1 ≤ j) :
    seq (2*j) = (seq j ^ 2 + 25 * den j ^ 2)^2 := by
  obtain ⟨x,y,s,t,k⟩ := pt_finite h
  have u : y ≠ 0 := fun e ↦ by
    have := CurveHeight.E_equation s
    rw [e] at this
    nlinarith [mul_pos (show 0 < x by linarith [k.gt])
      (show 0 < x^2-25 by nlinarith [k.gt])]
  obtain ⟨v,p,a,_⟩ := dbl s u
  rw [seq_pt,twice_index,seq_pt,den,t,a]
  change DuplicationBound.height (DuplicationBound.dupX x) =
    (DuplicationBound.height x ^ 2 + 25 * x.den ^ 2)^2
  apply Int.natCast_inj.mp
  push_cast
  rw [k.dup_num s,k.num.1]

end
end MandelbrotArea.Explicit
