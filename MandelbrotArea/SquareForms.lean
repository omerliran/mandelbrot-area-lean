module

public import MandelbrotArea.SquareCoordinates
public import MandelbrotArea.FactorSyntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Removing all mixed terms by translation and polarization
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors.Separated
noncomputable section

public inductive Expr (α : Type)
  | lit (n : ℤ)
  | var (i : α)
  | sq (i : α)
  | plus (a b : Expr α)
  | minus (a b : Expr α)
  | times (a : Expr α) (n : ℤ)

variable {α : Type} {f g : (α → ℕ) → ℕ}

@[expose] public def Expr.eval (x : α → ℕ) : Expr α → ℤ
  | .lit n => n
  | .var i => x i
  | .sq i => (x i:ℤ)^2
  | .plus a b => eval x a + eval x b
  | .minus a b => eval x a - eval x b
  | .times a n => eval x a * n

@[expose] public def pol (i j : α) : Expr (Index α) :=
  .minus (.minus (.plus (.sq (.inr (.pair i j))) (.sq (.inr .origin)))
    (.sq (.inr (.single i)))) (.sq (.inr (.single j)))

@[expose] public def lin {f : (α → ℕ) → ℕ} : Linear f → Expr (Index α)
  | .lit n => .lit n
  | .var i => .minus (.var (.inr (.single i))) (.var (.inr .origin))
  | .plus a b => .plus (lin a) (lin b)
  | .times n a => .times (lin a) n

@[expose] public def cross (i : α) {g : (α → ℕ) → ℕ} : Linear g → Expr (Index α)
  | .lit n => .times (lin (.var i)) (2*n)
  | .var j => pol i j
  | .plus a b => .plus (cross i a) (cross i b)
  | .times n a => .times (cross i a) n

@[expose] public def product (b : Linear g) {f : (α → ℕ) → ℕ} : Linear f → Expr (Index α)
  | .lit n => .times (lin b) (2*n)
  | .var i => cross i b
  | .plus l r => .plus (product b l) (product b r)
  | .times n a => .times (product b a) n

@[expose] public def quad {f : (α → ℕ) → ℕ} : Quad f → Expr (Index α)
  | .linear a => .times (lin a) 2
  | .plus a b => .plus (quad a) (quad b)
  | .prod a b => product b a

@[expose] public def row (p : Test α) : Expr (Index α) :=
  .minus (quad p.l) (quad p.r)

variable {u : Input α}

public lemma lin_val (h : Good u) (l : Linear f) :
    Expr.eval u (lin l) = f (X u) := by
  induction l with
  | lit => rfl
  | var i => exact h.one i
  | plus _ _ a b => rw [lin,Expr.eval,a,b,Nat.cast_add]
  | times _ _ a => rw [lin,Expr.eval,a,Nat.cast_mul]

public lemma cross_val (h : Good u) (i : α) (l : Linear f) :
    Expr.eval u (cross i l) = 2 * (X u i:ℤ) * f (X u) := by
  induction l with
  | lit n => rw [cross,Expr.eval,lin_val h]; ring
  | var j => exact h.product i j
  | plus _ _ a b => rw [cross,Expr.eval,a,b,Nat.cast_add]; ring
  | times _ _ a => rw [cross,Expr.eval,a,Nat.cast_mul]; ring

public lemma product_val (h : Good u) (a : Linear f) (b : Linear g) :
    Expr.eval u (product b a) = 2 * (f (X u):ℤ) * g (X u) := by
  induction a with
  | lit n => rw [product,Expr.eval,lin_val h]; ring
  | var i => exact cross_val h i b
  | plus _ _ l r => rw [product,Expr.eval,l,r,Nat.cast_add]; ring
  | times _ _ l => rw [product,Expr.eval,l,Nat.cast_mul]; ring

public lemma quad_val (h : Good u) (a : Quad f) :
    Expr.eval u (quad a) = 2 * (f (X u):ℤ) := by
  induction a with
  | linear a => rw [quad,Expr.eval,lin_val h,mul_comm]
  | plus _ _ l r => rw [quad,Expr.eval,l,r,Nat.cast_add,mul_add]
  | prod a b => rw [quad,product_val h,Nat.cast_mul,mul_assoc]

public theorem row_val (h : Good u) (p : Test α) :
    Expr.eval u (row p) = 2 * p.diff (X u) := by
  rw [row,Expr.eval,quad_val h,quad_val h,Test.diff,mul_sub]

end
end MandelbrotArea.Factors.Separated
