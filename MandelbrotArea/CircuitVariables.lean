module

public import MandelbrotArea.IntegerCircuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Projecting variables with unique values

The order of all coordinates is fixed by finite sums. Every comparison
of natural numbers adds either one slack variable or none.
-/

open Filter Function MandelbrotArea.Explicit MandelbrotArea.PolynomialGrid MvPolynomial
open scoped Topology Real

namespace MandelbrotArea.Circuit
noncomputable section

variable {α β : Type} {m : ℕ}

namespace Test

@[expose] public def hide {R : (α ⊕ Fin m → ℕ) → Prop} (p : Test R)
    (f : ∀ x u v, R (Sum.elim x u) → R (Sum.elim x v) → u=v) :
    Test (fun x ↦ ∃ u, R (Sum.elim x u)) := by
  let i : (α ⊕ Fin m) ⊕ Fin p.size → α ⊕ Fin (m+p.size) :=
    Sum.elim (Sum.map id first) (Sum.inr ∘ last)
  have e (x w) : evalZ (rename i p.cost) (Sum.elim x w) =
      evalZ p.cost (Sum.elim (Sum.elim x (w ∘ first)) (w ∘ last)) := by
    rw [renamed]
    apply congrArg (evalZ p.cost)
    funext j
    rcases j with (j|j)|j <;> rfl
  refine ⟨m+p.size,rename i p.cost,fun v ↦ by rw [renamed]; exact p.nonneg _,?_,?_⟩
  · intro x
    simp_rw [e]
    constructor
    · rintro ⟨u,a⟩
      obtain ⟨v,b⟩ := (p.spec _).mp a
      exact ⟨join u v,by rw [join_first,join_last]; exact b⟩
    · rintro ⟨w,a⟩
      exact ⟨_,(p.spec _).mpr ⟨_,a⟩⟩
  · intro x u v a b
    rw [e] at a b
    have h := f x _ _ ((p.spec _).mpr ⟨_,a⟩) ((p.spec _).mpr ⟨_,b⟩)
    rw [h] at a
    exact joined h (p.unique _ _ _ a b)

@[expose] public def one {R : (α ⊕ Fin 1 → ℕ) → Prop} (p : Test R)
    (f : ∀ x u v, R (Sum.elim x (fun _ ↦ u)) → R (Sum.elim x (fun _ ↦ v)) → u=v) :
    Test (fun x ↦ ∃ u : ℕ, R (Sum.elim x (fun _ ↦ u))) := by
  have h (u : Fin 1 → ℕ) : u = fun _ ↦ u 0 := funext fun i ↦ congrArg u (Subsingleton.elim i _)
  refine (p.hide ?_).congr ?_
  · intro x u v a b
    rw [h u,h v]
    rw [h u] at a
    rw [h v] at b
    exact congrArg (fun d (_ : Fin 1) ↦ d) (f x _ _ a b)
  · intro x
    constructor
    · rintro ⟨u,a⟩; rw [h u] at a; exact ⟨_,a⟩
    · rintro ⟨u,a⟩; exact ⟨_,a⟩

@[expose] public def zero (p : MvPolynomial α ℤ) : Test (fun x ↦ evalZ p x = 0) where
  size := 0
  cost := rename Sum.inl p ^ 2
  nonneg v := by rw [evalZ,map_pow]; exact sq_nonneg _
  spec x := by
    have w (y : Fin 0 → ℕ) :
        evalZ ((rename Sum.inl p)^2) (Sum.elim x y) = (evalZ p x)^2 := by
      simp [evalZ,eval_rename,comp_def]
    simp [w]
  unique _ _ _ _ _ := Subsingleton.elim _ _

end Test

/-- A polynomial recording a natural-valued expression. -/
public structure Value {α : Type} (f : (α → ℕ) → ℕ) where
  poly : MvPolynomial α ℤ
  atInput : ∀ x, evalZ poly x = (f x:ℤ)

namespace Value

variable {f g : (α → ℕ) → ℕ}

@[expose] public def var (i : α) : Value (fun x ↦ x i) :=
  ⟨X i,by simp [evalZ]⟩

@[expose] public def const (k : ℕ) : Value (fun _ : α → ℕ ↦ k) :=
  ⟨C k,by simp [evalZ]⟩

@[expose] public def lift (p : Value f) (i : α → β) : Value (fun x ↦ f (x ∘ i)) :=
  ⟨rename i p.poly,fun _ ↦ (renamed _ _ _).trans (p.atInput _)⟩

@[expose] public def add (p : Value f) (q : Value g) : Value (fun x ↦ f x + g x) :=
  ⟨p.poly+q.poly,fun x ↦ by
    rw [Nat.cast_add,← p.atInput,← q.atInput]
    exact map_add _ _ _⟩

@[expose] public def mul (p : Value f) (q : Value g) : Value (fun x ↦ f x * g x) :=
  ⟨p.poly*q.poly,fun x ↦ by
    rw [Nat.cast_mul,← p.atInput,← q.atInput]
    exact map_mul _ _ _⟩

@[expose] public def pow (p : Value f) (k : ℕ) : Value (fun x ↦ f x ^ k) :=
  ⟨p.poly^k,fun x ↦ by rw [Nat.cast_pow,← p.atInput]; exact map_pow _ _ _⟩

@[expose] public def eq (p : Value f) (q : Value g) : Test (fun x ↦ f x = g x) :=
  (Test.zero (p.poly - q.poly)).congr (fun x ↦ by
    rw [show evalZ (p.poly-q.poly) x = evalZ p.poly x - evalZ q.poly x from map_sub _ _ _,
      sub_eq_zero,p.atInput,q.atInput,Int.natCast_inj])

@[expose] public def le (p : Value f) (q : Value g) : Test (fun x ↦ f x ≤ g x) := by
  let a : Fin 1 := 0
  have h := ((p.lift Sum.inl).add (var (.inr a))).eq (q.lift Sum.inl)
  refine (h.one ?_).congr ?_
  · intro x u v
    change f x+u = g x → f x+v = g x → _
    omega
  · intro x
    change (∃ u : ℕ, f x+u=g x) ↔ _
    exact ⟨by rintro ⟨u,a⟩; omega,fun a ↦ ⟨g x-f x,by omega⟩⟩

@[expose] public def lt (p : Value f) (q : Value g) : Test (fun x ↦ f x < g x) :=
  (p.add (.const 1)).le q

@[expose] public def square (p : Value f) : Test (fun x ↦ IsSquare (f x)) := by
  let q : Value (fun x : α ⊕ Fin 1 → ℕ ↦ x (.inr 0)) := var _
  refine (((p.lift Sum.inl).eq (q.mul q)).one ?_).congr ?_
  · intro x u v
    change f x = u*u → f x = v*v → _
    intro a b
    nlinarith
  · intro x
    rfl

end Value

end
end MandelbrotArea.Circuit
