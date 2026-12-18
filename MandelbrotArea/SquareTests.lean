module

public import MandelbrotArea.QuadraticRows
public import MandelbrotArea.SquareForms
public import MandelbrotArea.SquareRigidity
public import MandelbrotArea.SquareInjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The separated family and its exact solutions
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors.Separated
noncomputable section

variable {α β : Type} {f : (α → ℕ) → ℕ}

@[expose] public def total (r : β → Expr α) : List β → Expr α
  | [] => .lit 0
  | i::l => .plus (r i) (total r l)

public theorem total_eval (r : β → Expr α) (l : List β) (x : α → ℕ) :
    Expr.eval x (total r l) = (l.map (fun i ↦ Expr.eval x (r i))).sum := by
  induction l with
  | nil => rfl
  | cons i l h => rw [total,Expr.eval,h,List.map_cons,List.sum_cons]

variable [Fintype α]

@[expose] public def code : Aux α → Expr (Index α)
  | .origin => .minus (.var (.inr .origin)) (.times (.plus (.lit 1)
      (total (fun i ↦ .sq (.inl i)) (Finset.univ (α:=α)).toList)) 100)
  | .single i => .minus (.minus (.var (.inr (.single i))) (.var (.inr .origin))) (.var (.inl i))
  | .positive i => .plus (.minus (.var (.inr (.positive i))) (.sq (.inr (.single i)))) (.sq (.inr .origin))
  | .pair i j => .minus (.minus (.plus (.var (.inr (.pair i j))) (.var (.inr .origin)))
      (.var (.inr (.single i)))) (.var (.inr (.single j)))
  | .lower i j => .minus (.var (.inr (.lower i j))) (pol i j)
  | .upper i j => .minus (.plus (.var (.inr (.upper i j))) (.var (.inr (.lower i j))))
      (.var (.inr .origin))

public theorem code_val (u : Input α) (i : Aux α) : Expr.eval u (code i) = err u i := by
  cases i with
  | origin =>
    rw [code,Expr.eval,Expr.eval,Expr.eval,Expr.eval,Expr.eval,total_eval,Finset.sum_map_toList,
      err,offset]
    simp only [Expr.eval,H,raw,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Nat.cast_sum,
      Nat.cast_pow]
    ring
  | _ => rfl

public abbrev Rows (t : Tests f) := Aux α ⊕ Fin t.rows.length
@[expose] public def family (t : Tests f) : Rows t → Expr (Index α) :=
  Sum.elim code (fun i ↦ row (t.rows.get i))
@[expose] public def diff (t : Tests f) (u : Input α) (j : Rows t) :=
  Expr.eval u (family t j)

public lemma aux (t : Tests f) (u : Input α) (i : Aux α) :
    diff t u (.inl i) = err u i := code_val _ _

public lemma main (t : Tests f) {u : Input α} (h : Good u) (i : Fin t.rows.length) :
    diff t u (.inr i) = 2 * t.diff (X u) i := row_val h _

public theorem accepted (t : Tests f) (u : Input α) :
    (∀ j, diff t u j = 0) ↔ (∀ i, t.diff (raw u) i = 0) ∧ embed (raw u) = u := by
  constructor
  · intro h
    have b := embed_of_zero (u:=u) (fun i ↦ (aux t u i).symm.trans (h _))
    refine ⟨fun i ↦ ?_,b⟩
    have q := h (.inr i)
    rwa [← b,main _ (embed_good _),embed_X,mul_eq_zero,or_iff_right (by decide : (2:ℤ) ≠ 0)] at q
  · rintro ⟨a,b⟩ (i|i)
    · rw [← b,aux,embed_err,Pi.zero_apply]
    · rw [← b,main _ (embed_good _),embed_X,a,mul_zero]

public theorem selected (t : Tests f) (i : α) {a : ℝ}
    (h : HasSum (select (unitWeight (fun x ↦ x i+1)) t.diff) a) :
    HasSum (select (unitWeight (fun u : Input α ↦ raw u i + 1)) (diff t)) a := by
  have miss (u : Input α) (b : u ∉ Set.range embed) :
      select (unitWeight (fun u : Input α ↦ raw u i+1)) (diff t) u = 0 := by
    rw [select]
    exact ite_eq_right (fun e ↦ b ⟨_,((accepted t u).mp e).2⟩)
  rw [← (show LeftInverse raw embed from embed_raw).injective.hasSum_iff miss]
  refine h.congr_fun fun x ↦ ?_
  simp only [comp_apply,select,accepted,embed_raw,unitWeight,and_true]
  split_ifs <;> rfl

end
end MandelbrotArea.Factors.Separated
