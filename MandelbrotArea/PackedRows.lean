module

public import MandelbrotArea.DigitTables
public import MandelbrotArea.DigitMask
public import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniformly representable rows of natural numbers

Length, a digit bound and the encoding in every sufficiently wide
power-of-two base all have finite expressions in the outside input.
The width may itself depend on that input.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

public abbrev Rows (X : Type) := ℕ → ℕ → X

public structure PackedDigits (L : ℕ → ℕ) (x : Rows ℕ) where
  U : ℕ → ℕ
  program : Term U
  limit : ∀ n i, i < L n → x n i < U n
  digits : ∀ b : ℕ → ℕ, Term b → (∀ n, U n ≤ 2^b n) →
    Term (fun n ↦ word (2^b n) (L n) (x n))

public structure Pack (L : ℕ → ℕ) (x : Rows ℕ) where
  len : Term L
  spec : PackedDigits L x

variable {L U B a b : ℕ → ℕ} {x y : Rows ℕ}

@[expose] public noncomputable def Term.uniform (l : Term L) (k : Term B) (p : ∀ n, 1 < B n) (h : Term a) :
    Term (fun n ↦ word (B n) (L n) (fun _ ↦ a n)) := by
  apply (h.mul (((k.pow l).sub (.const 1)).div (k.sub (.const 1)))).congr
  intro n
  rw [← word.geo (p n),word.scale]
  simp

@[expose] public noncomputable def Term.stair (l : Term L) (k : Term B) (p : ∀ n, 1 < B n) :
    Term (fun n ↦ word (B n) (L n) id) := by
  have g := ((k.pow l).sub (.const 1)).div (k.sub (.const 1))
  exact (((l.mul (k.pow l)).sub (k.mul g)).div (k.sub (.const 1))).congr
    (fun n ↦ (word.stair (p n) _).symm)

namespace Pack

@[expose] public noncomputable def congr (h : Pack L x) (a : ∀ n i, i < L n → x n i = y n i) : Pack L y := by
  obtain ⟨V,k,r,t⟩ := h.spec
  exact ⟨h.len,V,k,fun n i hi ↦ by rw [← a n i hi]; exact r n i hi,
    fun b c d ↦ (t b c d).congr fun n ↦ word.congr (a n)⟩

@[expose] public noncomputable def scalar (l : Term L) (h : Term a) : Pack L (fun n _ ↦ a n) := by
  refine ⟨l,_,h.add (.const 2),by intros; omega,?_⟩
  intro b c d
  exact l.uniform ((Term.const 2).pow c) (fun n ↦ by have := d n; omega) h

@[expose] public noncomputable def const (l : Term L) (k : ℕ) : Pack L (fun _ _ ↦ k) := scalar l (.const k)

@[expose] public noncomputable def index (l : Term L) : Pack L (fun _ i ↦ i) := by
  refine ⟨l,_,l.add (.const 2),by intros; omega,?_⟩
  intro b c d
  exact l.stair ((Term.const 2).pow c) (fun n ↦ by have := d n; omega)

@[expose] public noncomputable def single (h : Pack (fun _ ↦ 1) x) : Term (fun n ↦ x n 0) := by
  obtain ⟨U,k,_,f⟩ := h.spec
  exact (f U k (fun n ↦ Nat.lt_two_pow_self.le)).congr fun n ↦ word.unit _ _

@[expose] public noncomputable def add (h : Pack L x) (g : Pack L y) : Pack L (fun n i ↦ x n i + y n i) := by
  obtain ⟨U,u,k,s⟩ := h.spec
  obtain ⟨V,v,m,t⟩ := g.spec
  refine ⟨h.len,_,u.add v,fun n i hi ↦ Nat.add_lt_add (k _ _ hi) (m _ _ hi),?_⟩
  intro b c d
  exact ((s b c (fun n ↦ (Nat.le_add_right _ _).trans (d n))).add
    (t b c (fun n ↦ (Nat.le_add_left _ _).trans (d n)))).congr (fun n ↦ word.add _ _ _ _)

@[expose] public noncomputable def mul (h : Pack L x) (g : Pack L y) : Pack L (fun n i ↦ x n i * y n i) := by
  obtain ⟨U,u,k,s⟩ := h.spec
  obtain ⟨V,v,m,t⟩ := g.spec
  let r := fun n ↦ L n+1
  let T := fun n ↦ r n*r n+1
  have a : Term r := h.len.add (.const 1)
  have z : Term T := (a.mul a).add (.const 1)
  have lim := ((u.add v).add ((a.mul a).mul (u.mul v))).add (.const 2)
  refine ⟨h.len,_,lim,?_,?_⟩
  · intro n i hi
    have q := Nat.mul_le_mul (k n i hi).le (m n i hi).le
    have p : 1 ≤ r n*r n := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have := Nat.mul_le_mul_right (U n*V n) p
    omega
  intro b c d
  have l (n) : U n ≤ 2^(b n*r n) :=
    (show U n ≤ 2^b n by have := d n; omega).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have f (n) : V n ≤ 2^(b n*(T n+1-r n)) := by
    have p : r n < T n+1 := by unfold T r; nlinarith
    exact (show V n ≤ 2^b n by have := d n; omega).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt p)))
  have z' := (s _ (c.mul a) l).mul (t _ (c.mul ((z.add (.const 1)).sub a)) f)
  have C := (Term.const 2).pow c
  apply ((z'.mod ((C.pow z).sub (.const 1))).mod (C.pow h.len)).congr
  intro n
  have ub : (∑ i ∈ range (L n), ∑ j ∈ range (L n), x n i * y n j) ≤
      r n*r n*(U n*V n) := by
    calc
      _ ≤ ∑ _i ∈ range (L n), ∑ _j ∈ range (L n), U n * V n :=
        sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ Nat.mul_le_mul
          (k _ _ (mem_range.mp hi)).le (m _ _ (mem_range.mp hj)).le
      _ = L n * L n * (U n * V n) := by simp [mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
  rw [pow_mul 2 (b n) (r n),pow_mul 2 (b n) (T n+1-r n)]
  exact word.multiply (by have := d n; omega) rfl rfl

@[expose] public noncomputable def sub (h : Pack L x) (g : Pack L y) : Pack L (fun n i ↦ x n i - y n i) := by
  obtain ⟨U,u,k,s⟩ := h.spec
  obtain ⟨V,v,m,t⟩ := g.spec
  refine ⟨h.len,_,((u.add v).add (.const 2)).mul (.const 2),?_,?_⟩
  · intro n i hi
    have := k _ _ hi
    omega
  intro b c d
  have p (n) : b n - 1 + 1 = b n := by
    have := d n
    cases e : b n with
    | zero => rw [e,pow_zero] at this; omega
    | succ j => omega
  have q (n) : U n+V n+2 ≤ 2^(b n-1) := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
    rw [← pow_succ,p]
    exact d n
  have C := (Term.const 2).pow c
  have H := (Term.const 2).pow (c.sub (.const 1))
  have E := h.len.uniform C (fun n ↦ by have := d n; omega) H
  have Z := (E.add (s _ c (fun n ↦ by have := d n; omega))).sub
    (t _ c (fun n ↦ by have := d n; omega))
  apply (Z.band ((H.sub (.const 1)).mul ((Z.band E).div H))).congr
  intro n
  have r := word.cut (s := b n-1) (f := x n) (g := y n) (L := L n)
    (fun i hi ↦ by have := q n; have := k n i hi; omega)
    (fun i hi ↦ by have := q n; have := m n i hi; omega)
  rw [p] at r
  exact r

end Pack

end MandelbrotArea.ArithmeticTerm
