module

public import MandelbrotArea.HeightSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A single quadratic relation for the two neighbors

The projective form keeps roots at infinity. It follows from the
symmetric addition law in Mathlib, including tangent pairs.
-/

open Filter OAI.SingleFold OAI.SingleFold.EllipticModel WeierstrassCurve.Affine.Point
open scoped Topology Real

namespace MandelbrotArea.Explicit
noncomputable section

private def probe (a b : ℕ) (v : Fin 3 → ℚ) : ℚ :=
  v 0 * b^2 - v 1 * a * b + v 2 * a^2

private lemma probe_zero (a b : ℕ) (X Y : E.Point) (t : ℚ) (p : t ≠ 0) :
    probe a b (t • sym2x X Y) = 0 ↔ Line X a b ∨ Line Y a b := by
  have e : probe a b (t • sym2x X Y) =
      t*((X.xRep 0*b-X.xRep 1*a)*(Y.xRep 0*b-Y.xRep 1*a)) := by
    simp [probe,sym2x_eq]
    ring
  rw [e,mul_eq_zero,or_iff_right p,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  rfl

private def bisect (x r : ℚ) (u v : ℕ) : ℚ :=
  (x-r)^2*u^2 + (x*r+25)^2*v^2 - 2*(x+r)*(x*r-25)*u*v

private lemma bisect_iff {x y r s : ℚ} (p : E.Nonsingular x y) (q : E.Nonsingular r s)
    (u v : ℕ) :
    bisect x r u v = 0 ↔
      Line (some x y p + some r s q) u v ∨ Line (some x y p - some r s q) u v := by
  obtain ⟨t,h,e⟩ := sym2x_add_sub_eq_addSubMap_sym2x (some x y p) (some r s q)
  rw [addSubMap_sym2x_some_some] at e
  rw [← probe_zero _ _ _ _ t h,e]
  apply iff_of_eq
  congr 1
  simp [probe,bisect,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

open ValuationRank (G)

public lemma initial :
    ∃ y, ∃ p : E.Nonsingular (1681/144) y, pt 1 = some (1681/144) y p := by
  obtain ⟨t,e,v,_⟩ := dbl (x:=25/4) (y:=75/8) (E.equation_iff_nonsingular.mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff,E,CurveHeight.E])) (by norm_num)
  have k : ∃ y, ∃ p : E.Nonsingular (DuplicationBound.dupX (25/4)) y,
      pt 1 = some (DuplicationBound.dupX (25/4)) y p := by
    rw [pt_one,G]
    exact ⟨t,e,v⟩
  rwa [show DuplicationBound.dupX (25/4) = 1681/144 by norm_num [DuplicationBound.dupX]] at k

@[expose] public def Edge (a b u v : ℕ) : Prop :=
  ((144*(a:ℤ)-1681*b)^2*u^2 + (1681*(a:ℤ)+3600*b)^2*v^2) =
    2*(144*(a:ℤ)+1681*b)*(1681*a-3600*b)*u*v

private lemma edge_eq (a b u v : ℕ) (p : 0 < b) :
    Edge a b u v ↔ bisect ((a:ℚ)/b) (1681/144) u v = 0 := by
  have e : ((144*(a:ℚ)-1681*b)^2*u^2 + (1681*(a:ℚ)+3600*b)^2*v^2) -
      2*(144*(a:ℚ)+1681*b)*(1681*a-3600*b)*u*v =
      (144*(b:ℚ))^2*bisect ((a:ℚ)/b) (1681/144) u v := by
    unfold bisect
    field_simp
    ring
  rw [← mul_eq_zero_iff_left (show (144*(b:ℚ))^2 ≠ 0 by positivity),← e,sub_eq_zero]
  unfold Edge
  norm_cast

public theorem adjacent {k : ℕ} (p : 1 ≤ k) (u v : ℕ) :
    Edge (seq k) (den k) u v ↔ Line (pt (k+1)) u v ∨ Line (pt (k-1)) u v := by
  obtain ⟨x,y,h,t,_⟩ := pt_finite p
  obtain ⟨z,r,e⟩ := initial
  have l := (present k).2
  rw [t,line_finite] at l
  have q : (seq k:ℚ)/den k = x := (div_eq_iff (by exact_mod_cast (den_pos p).ne')).mpr l.symm
  rw [edge_eq _ _ _ _ (den_pos p),pt_prev p,pt_step k,t,e,q]
  exact bisect_iff h r _ _

end
end MandelbrotArea.Explicit
