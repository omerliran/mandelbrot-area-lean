module

public import MandelbrotArea.NeighborForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A unique six-coordinate test for three consecutive pairs

The central projective pair comes first. The other two have to be
distinct and ordered by numerator. The test uses the same two equations
when the first of the neighbors is the point at infinity.
-/

open Filter OAI.SingleFold OAI.SingleFold.EllipticModel WeierstrassCurve.Affine.Point
open scoped Topology Real

namespace MandelbrotArea.Explicit
noncomputable section

public abbrev Six := Fin 6 → ℕ

@[expose] public def block (k : ℕ) : Six :=
  ![seq k,den k,seq (k-1),den (k-1),seq (k+1),den (k+1)]

@[expose] public def Triplet (w : Six) :=
  Accept (w 0) (w 1) ∧ Base (w 2) (w 3) ∧ Base (w 4) (w 5) ∧
    Edge (w 0) (w 1) (w 2) (w 3) ∧ Edge (w 0) (w 1) (w 4) (w 5) ∧ w 2 < w 4

public theorem good_block {k : ℕ} (p : 1 ≤ k) : Triplet (block k) :=
  ⟨accepted p,(present _).1,(present _).1,(adjacent p _ _).mpr (.inr (present _).2),
    (adjacent p _ _).mpr (.inl (present _).2),seq_strict (show k-1 < k+1 by omega)⟩

public lemma Triplet.spec {w : Six} (h : Triplet w) :
    ∃ k, 1 ≤ k ∧ w = block k := by
  obtain ⟨l,u,v,d,e,z⟩ := h
  obtain ⟨k,p,a,b⟩ := l.member
  rw [a,b,adjacent p] at d e
  have t : seq (k-1) < seq (k+1) := seq_strict (by omega)
  have f {j r s : ℕ} (u : Base r s) (k : Line (pt j) r s) :
      r=seq j ∧ s=den j := Line.unique u (present _).1 k (present _).2
  have l := d.imp (f u) (f u)
  have m := e.imp (f v) (f v)
  have D : w 2 = seq (k-1) ∧ w 3 = den (k-1) := l.resolve_left (by omega)
  have E : w 4 = seq (k+1) ∧ w 5 = den (k+1) := m.resolve_right (by omega)
  refine ⟨k,p,?_⟩
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact D.1
  · exact D.2
  · exact E.1
  · exact E.2

@[expose] public def squareTest (x y : Six) : Prop :=
  let d := (x 0 ^ 2 + 25*x 1 ^ 2)^2 * y 0 * 1681
  let e := x 0 ^ 2 * y 4
  d ≤ 128 * e ∧ e ≤ 128 * d

public lemma squareTest_iff {k r : ℕ} (p : 1 ≤ k) (l : 1 ≤ r) :
    squareTest (block k) (block r) ↔ r = k^2 := by
  have t := window p l
  rw [seq_double p] at t
  exact t

@[expose] public def system (u v : ℕ) (x y : Six) :=
  Triplet x ∧ Triplet y ∧ x 0 ≤ u+1681 ∧ u+1681 < x 4 ∧ squareTest x y ∧ y 0 = v

public theorem system_iff (u v : ℕ) (x y : Six) :
    system u v x y ↔ x = block (rankAt u) ∧ y = block (rankAt u ^ 2) ∧ v = cutoff u := by
  constructor
  · rintro ⟨a,b,g,h,t,r⟩
    obtain ⟨k,p,rfl⟩ := a.spec
    obtain ⟨j,q,rfl⟩ := b.spec
    have e := rankAt_iff.mp (show Brackets u k from ⟨p,g,h⟩)
    rw [(squareTest_iff p q).mp t,e] at r ⊢
    exact ⟨rfl,rfl,r.symm⟩
  · rintro ⟨rfl,rfl,rfl⟩
    obtain ⟨p,g,h⟩ := rankAt_iff.mpr (rfl : rankAt u = _)
    have q : 1 ≤ rankAt u ^ 2 := one_le_pow₀ p
    exact ⟨good_block p,good_block q,g,h,(squareTest_iff p q).mpr rfl,rfl⟩

end
end MandelbrotArea.Explicit
