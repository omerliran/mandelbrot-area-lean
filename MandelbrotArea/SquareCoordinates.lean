module

public import MandelbrotArea.FactorBudget
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Auxiliary coordinates for removing mixed products

A distinguished origin H is much larger than the represented values.
At a solution, Aᵢ = H + xᵢ and Bᵢⱼ = H + xᵢ + xⱼ. Polarization then
requires only separate squares, and two nonnegative slacks bound the
difference of squares between zero and H.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors.Separated
noncomputable section

public inductive Aux (α : Type)
  | origin
  | single (i : α)
  | positive (i : α)
  | pair (i j : α)
  | lower (i j : α)
  | upper (i j : α)
  deriving Fintype

public abbrev Index (α : Type) := α ⊕ Aux α
public abbrev Input (α : Type) := Index α → ℕ
variable {α : Type}

@[expose] public def raw (u : Input α) (i : α) := u (.inl i)
@[expose] public def H (u : Input α) := u (.inr .origin)
@[expose] public def A (u : Input α) (i : α) := u (.inr (.single i))
@[expose] public def B (u : Input α) (i j : α) := u (.inr (.pair i j))
@[expose] public def X (u : Input α) (i : α) := A u i - H u

@[expose] public def polarized (u : Input α) (i j : α) : ℤ :=
  (B u i j:ℤ)^2 + (H u:ℤ)^2 - (A u i:ℤ)^2 - (A u j:ℤ)^2

public structure Good (u : Input α) : Prop where
  nonneg : ∀ i, H u ≤ A u i
  pair : ∀ i j, B u i j + H u = A u i + A u j

public theorem Good.one {u : Input α} (p : Good u) (i : α) :
    (A u i:ℤ) - H u = (X u i:ℤ) := by unfold X; have := p.nonneg i; omega

public theorem Good.product {u : Input α} (p : Good u) (i j : α) :
    polarized u i j = 2 * (X u i:ℤ) * X u j := by
  have e : (B u i j:ℤ) = A u i + (A u j:ℤ) - H u := by have := p.pair i j; omega
  rw [polarized,e,← p.one i,← p.one j]
  ring

variable [Fintype α]

@[expose] public def offset (x : α → ℕ) := 100 * (1 + ∑ i, x i ^ 2)

public lemma room (x : α → ℕ) (i : α) : 100 * (x i ^ 2 + 1) ≤ offset x := by
  unfold offset
  rw [add_comm (x i ^ 2)]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Finset.single_le_sum (f:=fun j ↦ x j ^ 2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) _)

@[expose] public def err (u : Input α) : Aux α → ℤ
  | .origin => (H u:ℤ) - offset (raw u)
  | .single i => (A u i:ℤ) - H u - raw u i
  | .positive i => (u (.inr (.positive i)):ℤ) - (A u i:ℤ)^2 + (H u:ℤ)^2
  | .pair i j => (B u i j:ℤ) + H u - A u i - A u j
  | .lower i j => (u (.inr (.lower i j)):ℤ) - polarized u i j
  | .upper i j => (u (.inr (.upper i j)):ℤ) + u (.inr (.lower i j)) - H u

@[expose] public def embed (x : α → ℕ) : Input α :=
  Sum.elim x fun i ↦ match i with
    | .origin => offset x
    | .single i => offset x + x i
    | .positive i => 2*(offset x)*x i + x i ^ 2
    | .pair i j => offset x + x i + x j
    | .lower i j => 2*x i*x j
    | .upper i j => offset x - 2*x i*x j

public theorem embed_good (x : α → ℕ) : Good (embed x) := by
  constructor
  · exact fun i ↦ Nat.le_add_right _ _
  intro i j
  change offset x + x i + x j + offset x = offset x + x i + (offset x + x j)
  ring

public theorem embed_raw (x : α → ℕ) : raw (embed x) = x := rfl

public theorem embed_X (x : α → ℕ) : X (embed x) = x := by
  funext i
  change offset x + x i - offset x = _
  omega

public theorem embed_err (x : α → ℕ) : err (embed x) = 0 := by
  funext a
  have b (i j : α) : 2*x i*x j ≤ offset x := by
    nlinarith [room x i,room x j,sq_nonneg ((x i:ℤ)-x j)]
  cases a with
  | origin => exact sub_self _
  | lower i j =>
    rw [err,(embed_good x).product,embed_X]
    change (↑(2*x i*x j):ℤ) - _ = 0
    push_cast
    ring
  | upper i j =>
    change (↑(offset x - 2*x i*x j):ℤ) + ↑(2*x i*x j) - ↑(offset x) = 0
    have := b i j
    omega
  | _ =>
    simp only [err,H,A,B,embed,raw,Sum.elim_inr,Sum.elim_inl,Pi.zero_apply]
    push_cast
    ring

end
end MandelbrotArea.Factors.Separated
