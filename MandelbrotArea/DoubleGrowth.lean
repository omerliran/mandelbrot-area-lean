module

public import MandelbrotArea.ExactDuplication
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Growth of the height of a doubled point

We fix the height used in the lattice construction at m = 2.
Every non-torsion input starts above the gap 184.
-/

open Filter OAI.SingleFold OAI.SingleFold.EllipticModel WeierstrassCurve.Affine.Point
open scoped Topology Real

namespace MandelbrotArea.Explicit
noncomputable section

open DuplicationBound

private lemma big {x y : ℚ} (h : E.Nonsingular x y) (p : y ≠ 0) :
    185 ≤ height (dupX x) := by
  by_cases l : height x < 185
  · have e := CurveHeight.E_equation h
    rcases small_points e l with g|g|g|g|g|g|g
    all_goals subst x
    · norm_num at e; exact (p e).elim
    · norm_num at e; exact (p e).elim
    · norm_num at e; exact (p e).elim
    all_goals decide +kernel
  · exact (le_of_not_gt l).trans (height_dup_strict (CurveHeight.E_equation h) p).le

public lemma dbl {x y : ℚ} (h : E.Nonsingular x y) (p : y ≠ 0) :
    ∃ t, ∃ e : E.Nonsingular (dupX x) t, (2:ℕ) • some x y h = some (dupX x) t e ∧
      ThreeSquares (dupX x) := by
  have v : (x^2+25)^2/(4*y^2) = dupX x := by
    dsimp [dupX]
    congr 1
    linear_combination 4 * CurveHeight.E_equation h
  have r : ∃ a, ∃ b : E.Nonsingular ((x^2+25)^2/(4*y^2)) a,
      (2:ℕ) • some x y h = some ((x^2+25)^2/(4*y^2)) a b ∧
        ThreeSquares ((x^2+25)^2/(4*y^2)) := by
    obtain ⟨t,e⟩ := Torsion.duplication h p
    exact ⟨_,t,e,three h p⟩
  rwa [v] at r

public lemma double_cases (Q : E.Point) :
    (2:ℕ) • Q = 0 ∨ ∃ x y, ∃ h : E.Nonsingular x y,
      (2:ℕ) • Q = some x y h ∧ ThreeSquares x ∧ 185 ≤ height x := by
  cases Q with
  | zero => left; rw [← zero_def,nsmul_zero]
  | some x y h =>
    by_cases p : y = 0
    · left
      rw [two_smul,add_self_of_Y_eq (by simp [WeierstrassCurve.Affine.negY,p])]
    obtain ⟨t,v,a,b⟩ := dbl h p
    exact Or.inr ⟨_,t,v,a,b,big h p⟩

public lemma minimum (Q : E.Point) (h : ¬IsOfFinAddOrder Q) : 185 ≤ W 2 Q := by
  obtain l|⟨x,y,e,a,_,b⟩ := double_cases Q
  · exact False.elim (h ((Torsion.torsion_iff Q).mpr l))
  · rw [W,a]; exact b

public lemma growth (Q : E.Point) :
    W 2 Q ^ 4 ≤ W 2 ((2:ℕ) • Q) ∧ W 2 ((2:ℕ) • Q) ≤ 4 * W 2 Q ^ 4 := by
  unfold W
  obtain l|⟨x,y,e,a,k,b⟩ := double_cases Q
  · rw [l,nsmul_zero]
    norm_num [show Hx 0 = 1 from rfl]
  · have y0 : y ≠ 0 := fun t ↦ by
      have := height_y_zero (CurveHeight.E_equation e) t
      omega
    obtain ⟨t,v,u,_⟩ := dbl e y0
    rw [a,u]
    exact k.height e

public lemma W_G : W 2 ValuationRank.G = 1681 := by
  obtain ⟨t,e,v,_⟩ := dbl (x:=25/4) (y:=75/8) (E.equation_iff_nonsingular.mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff,E,CurveHeight.E])) (by norm_num)
  rw [W,ValuationRank.G,v]
  change height (dupX (25/4)) = _
  decide +kernel

end
end MandelbrotArea.Explicit
