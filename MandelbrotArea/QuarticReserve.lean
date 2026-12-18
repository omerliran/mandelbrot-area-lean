module

public import MandelbrotArea.QuarticRadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A polynomial bound on the number of rejected assignments
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic.Zeta
noncomputable section

open ArithmeticTerm PureZeta MeasureTheory Periods PolynomialGrid
variable {D n m s E v u k : ℕ} {f g : ℕ → ℕ} {a : ℝ}

public theorem small_failure (t : Template) (z : Fin (size (2+t.m)) → ℕ)
    (h : reject t n z) : ∀ i, z i < (n+1)^4 := by
  let d := 2+t.m
  let E := residual t.seed t.tests z
  have y : total (V z) (U z) t.seed (left z) (right z) t.tests = E := rfl
  have v : E ≠ 0 := h.1
  have b := budget_box (budget y.le) (invalid y v) (Nat.pos_of_ne_zero v)
  have p : weight d * E ≤ n := (Nat.le_add_left _ _).trans_eq h.2
  have e : 5 ≤ weight d := by unfold weight size; omega
  have k := Nat.pow_le_pow_left ((Nat.mul_le_mul_right E e).trans (p.trans (Nat.le_succ n))) 4
  exact all_slots (G := fun x ↦ x < (n+1)^4) z
    (fun i ↦ (b.2.2 i).1.trans_le k) (fun i ↦ (b.2.2 i).2.trans_le k)
    (b.1.trans_le k) (b.2.1.trans_le k)

public theorem polynomial_bound (t : Template) (n : ℕ) :
    missed t.seed n ≤ (n+1)^(4*size (2+t.m)) := by
  classical
  obtain ⟨l,h,y⟩ := rejected t n
  let index : l → (Fin (size (2+t.m)) → Fin ((n+1)^4)) := fun z i ↦
    ⟨z.val i,small_failure t z.val ((h z.val).mp z.property) i⟩
  have g : Injective index := by
    intro x y e
    exact Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun e i))
  have b := Fintype.card_le_of_injective index g
  rw [Fintype.card_coe,y,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at b
  rwa [pow_mul]

end
end MandelbrotArea.LatticeTheta.Quartic.Zeta
