module

public import MandelbrotArea.SingleFold.Power
public import MandelbrotArea.NaturalFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Single-fold polynomial graphs of arithmetic terms

Only the single-fold power theorem is needed from the general construction.
We prove the remaining closure properties directly. In particular integer
division uses Lean's convention at zero and natural subtraction is truncated.
-/

open Filter Function OAI.SingleFold OAI.SingleFold.Compiler
open scoped Topology Real

namespace MandelbrotArea.PolynomialGrid
noncomputable section

private lemma sub_graph :
    SF (fun z : Fin 3 → ℕ ↦ z 2 = z 0 - z 1) := by
  have x := ScalarSF.proj (0 : Fin 3)
  have y := ScalarSF.proj (1 : Fin 3)
  have q := ScalarSF.proj (2 : Fin 3)
  have u := ((x.lt y).and (q.eq (.const 0))).or
    ((q.add y).eq x) (by intro z; omega)
  exact u.congr fun z ↦ by omega

private lemma div_graph :
    SF (fun z : Fin 3 → ℕ ↦ z 2 = z 0 / z 1) := by
  have x := ScalarSF.proj (0 : Fin 3)
  have y := ScalarSF.proj (1 : Fin 3)
  have q := ScalarSF.proj (2 : Fin 3)
  have h := (q.mul y).le x
  have k := x.lt ((q.add (.const 1)).mul y)
  have u := ((y.eq (.const 0)).and (q.eq (.const 0))).or
    (h.and k) (by
      intro z
      rintro ⟨⟨e,_⟩,_,i⟩
      simp [e] at i)
  refine u.congr ?_
  intro z
  by_cases e : z 1 = 0
  · simp [e]
  · simp only [e,false_and,false_or]
    have p := Nat.pos_of_ne_zero e
    exact ⟨fun a ↦ (Nat.div_eq_of_lt_le a.1 a.2).symm,fun a ↦
      ⟨(Nat.le_div_iff_mul_le p).mp a.le,
        (Nat.div_lt_iff_lt_mul p).mp (by omega)⟩⟩

private lemma pow_graph :
    SF (fun z : Fin 3 → ℕ ↦ z 2 = z 0 ^ z 1) := by
  have x := ScalarSF.proj (0 : Fin 3)
  have y := ScalarSF.proj (1 : Fin 3)
  have q := ScalarSF.proj (2 : Fin 3)
  have h := (x.eq (.const 0)).and (((y.eq (.const 0)).and (q.eq (.const 1))).or
    (((ScalarSF.const 0).lt y).and (q.eq (.const 0))) (by intro z; omega))
  have k := (x.eq (.const 1)).and (q.eq (.const 1))
  have u := (h.or k (by intro z; omega)).or PowerCompilation.power
    (by intro z; omega)
  refine u.congr ?_
  intro z
  rcases lt_or_ge (z 0) 2 with l|l
  · rcases (by omega : z 0 = 0 ∨ z 0 = 1) with e|e
    · rcases (z 1).eq_zero_or_pos with i|i
      · simp [e,i]
      · simp [e,i.ne',i,Nat.zero_pow i]
    · simp [e]
  · have a : z 0 ≠ 0 := by omega
    have b : z 0 ≠ 1 := by omega
    simp [a,b,l]

private lemma binary {α : Type} {f g : (α → ℕ) → ℕ} {op : ℕ → ℕ → ℕ}
    (h : SF (fun z : Fin 3 → ℕ ↦ z 2 = op (z 0) (z 1)))
    (a : ScalarSF f) (b : ScalarSF g) : ScalarSF (fun x ↦ op (f x) (g x)) := by
  let ij : Fin 3 → (Unit ⊕ Unit) ⊕ Unit :=
    ![.inl (.inl ()),.inl (.inr ()),.inr ()]
  have e : ScalarSF (fun z : Unit ⊕ Unit → ℕ ↦ op (z (.inl ())) (z (.inr ()))) := by
    refine (h.reindex ij).congr ?_
    intro z
    exact ⟨fun l ↦ funext fun j ↦ by cases j; exact l,fun l ↦ congrFun l ()⟩
  exact MapSF.comp e (MapSF.pair a b)

public theorem graph {α : Type} (i : α) {f : ℕ → ℕ} (p : ArithmeticTerm.Formula f) :
    ScalarSF (fun x ↦ f (x i)) := by
  induction p with
  | const a => exact .const a
  | input => exact .proj i
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact binary (op := Nat.sub) sub_graph a b
  | mul _ _ a b => exact a.mul b
  | div _ _ a b => exact binary (op := Nat.div) div_graph a b
  | pow _ _ a b => exact binary (op := fun x y ↦ x^y) pow_graph a b

end
end MandelbrotArea.PolynomialGrid
