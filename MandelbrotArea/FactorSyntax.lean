module

public import MandelbrotArea.FactorBudget
public import MandelbrotArea.QuarticPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Quadratic integer tests with a checked sum of squares
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors
noncomputable section

open LatticeTheta

variable {α β : Type} {f g h k : (α → ℕ) → ℕ}

public inductive Linear {α : Type} : ((α → ℕ) → ℕ) → Type
  | lit (n : ℕ) : Linear (fun _ ↦ n)
  | var (i : α) : Linear (fun x ↦ x i)
  | plus {f g : (α → ℕ) → ℕ} : Linear f → Linear g → Linear (fun x ↦ f x + g x)
  | times {f : (α → ℕ) → ℕ} (n : ℕ) : Linear f → Linear (fun x ↦ f x * n)

public inductive Quad {α : Type} : ((α → ℕ) → ℕ) → Type
  | linear {f : (α → ℕ) → ℕ} : Linear f → Quad f
  | plus {f g : (α → ℕ) → ℕ} : Quad f → Quad g → Quad (fun x ↦ f x + g x)
  | prod {f g : (α → ℕ) → ℕ} : Linear f → Linear g → Quad (fun x ↦ f x * g x)

public structure Test (α : Type) where
  f : (α → ℕ) → ℕ
  g : (α → ℕ) → ℕ
  l : Quad f
  r : Quad g

@[expose] public def Test.diff (p : Test α) (x : α → ℕ) : ℤ := (p.f x:ℤ) - p.g x

@[expose] public def price (x : α → ℕ) (l : List (Test α)) :=
  (l.map (fun p ↦ (p.diff x).natAbs^2)).sum

public structure Tests (f : (α → ℕ) → ℕ) where
  rows : List (Test α)
  total : ∀ x, price x rows = f x

namespace Tests

@[expose] public def test (a : Quad f) (b : Quad g) (c : Linear h) (d : Linear k) :
    Tests (fun x ↦ loss (f x) (g x) (h x) (k x)) := by
  refine ⟨[⟨_,_,a.plus b,.prod c d⟩],fun x ↦ ?_⟩
  simp only [price, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Test.diff]
  rw [← Int.natCast_inj, Nat.cast_pow,Int.natAbs_sq,loss_int,Nat.cast_add,Nat.cast_mul]

@[expose] public def check (a : Quad f) (c : Linear h) (d : Linear k) :
    Tests (fun x ↦ loss (f x) 0 (h x) (k x)) :=
  test a (.linear (.lit 0)) c d

@[expose] public def plus (a : Tests f) (b : Tests g) :
    Tests (fun x ↦ f x + g x) :=
  ⟨a.rows ++ b.rows,fun x ↦ by rw [← a.total,← b.total,price,price,price,List.map_append,
    List.sum_append]⟩

@[expose] public def list (l : List β) {F : β → (α → ℕ) → ℕ} (a : ∀ i, Tests (F i)) :
    Tests (fun x ↦ (l.map (fun i ↦ F i x)).sum) :=
  match l with
  | [] => ⟨[],by simp [price]⟩
  | i::t => (a i).plus (list t a)

@[expose] public def sum (s : Finset β) {F : β → (α → ℕ) → ℕ} (a : ∀ i, Tests (F i)) :
    Tests (fun x ↦ ∑ i ∈ s, F i x) := by
  simp_rw [← Finset.sum_map_toList]
  exact list _ a

end Tests

namespace Linear

@[expose] public def list (l : List β) {F : β → (α → ℕ) → ℕ} (a : ∀ i, Linear (F i)) :
    Linear (fun x ↦ (l.map (fun i ↦ F i x)).sum) :=
  match l with
  | [] => lit 0
  | i::t => (a i).plus (list t a)

@[expose] public def sum (s : Finset β) {F : β → (α → ℕ) → ℕ} (a : ∀ i, Linear (F i)) :
    Linear (fun x ↦ ∑ i ∈ s, F i x) := by
  simp_rw [← Finset.sum_map_toList]
  exact list _ a

end Linear

end
end MandelbrotArea.Factors
