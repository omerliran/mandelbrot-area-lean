module

public import MandelbrotArea.PackedTrajectories
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Pairing

/-!
# Tuples in arithmetic expressions

Pair using squares. Unpairing needs just the integer square root, which
is a count of successful comparisons in a bounded range.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

variable {L : ℕ → ℕ} {u v : Rows ℕ}

@[expose] public noncomputable def Pack.join (a : Pack L u) (b : Pack L v) :
    Pack L (fun n i ↦ Nat.pair (u n i) (v n i)) :=
  (a.lt b).select ((b.mul b).add a) (((a.mul a).add a).add b)

@[expose] public noncomputable def Pack.sqrt (a : Pack L u) : Pack L (fun n i ↦ (u n i).sqrt) := by
  let h := fun n i j ↦ truth ((j+1)*(j+1) ≤ u n i)
  have k : Pack L (fun n i ↦ ∑ j ∈ range (u n i), h n i j) := by
    apply a.sum
    intro D d p
    have j := (Pack.columns d p a.len).add (Pack.const (a.len.mul d) 1)
    exact ((j.mul j).le (a.duplicate d p)).pack
  apply k.congr
  intro n i _
  have e (j) : h n i j = truth (j < (u n i).sqrt) := by
    unfold h
    rw [← Nat.le_sqrt,Nat.succ_le_iff]
  simp_rw [e]
  exact count_lt (Nat.sqrt_le_self _)

@[expose] public noncomputable def Pack.left (a : Pack L u) : Pack L (fun n i ↦ (Nat.unpair (u n i)).1) := by
  have x := a.sqrt
  have y := a.sub (x.mul x)
  apply ((y.lt x).select y x).congr
  intro n i _
  unfold Nat.unpair
  dsimp only
  split <;> rfl

@[expose] public noncomputable def Pack.right (a : Pack L u) : Pack L (fun n i ↦ (Nat.unpair (u n i)).2) := by
  have x := a.sqrt
  have y := a.sub (x.mul x)
  apply ((y.lt x).select x (y.sub x)).congr
  intro n i _
  unfold Nat.unpair
  dsimp only
  split <;> rfl

/-- Types with a single natural code. -/
public class Format (X : Type) where
  equiv : X ≃ ℕ

public instance : Format ℕ := ⟨Equiv.refl _⟩

variable {X Y : Type} [Format X] [Format Y]

public instance : Format (X × Y) :=
  ⟨(Equiv.prodCongr Format.equiv Format.equiv).trans Nat.pairEquiv⟩

@[expose] public def code (x : X) := Format.equiv x

@[expose] public def decode (X : Type) [Format X] (n : ℕ) : X := Format.equiv.symm n

@[simp] public theorem decode_code (x : X) : decode X (code x) = x := Equiv.symm_apply_apply _ _
@[simp] public theorem code_decode (n : ℕ) : code (decode X n) = n := Equiv.apply_symm_apply _ _

@[simp] public lemma code_nat (a : ℕ) : code a = a := rfl

public lemma code_pair (x : X) (y : Y) : code (x,y) = Nat.pair (code x) (code y) := rfl

@[expose] public def Data (L : ℕ → ℕ) (x : Rows X) :=
  Pack L (fun n i ↦ code (x n i))

namespace Data

variable {x : Rows X} {y : Rows Y} {z : Rows (X × Y)}

@[expose] public noncomputable def pack (h : Data L x) : Pack L (fun n i ↦ code (x n i)) := h

@[expose] public noncomputable def len (h : Data L x) : Term L := h.pack.len

@[expose] public noncomputable def nat (h : Data L u) : Pack L u := h

@[expose] public noncomputable def of_nat (h : Pack L u) : Data L u := h

@[expose] public noncomputable def const (l : Term L) (c : X) : Data L (fun _ _ ↦ c) := Pack.const l (code c)

@[expose] public noncomputable def congr (a : Data L x) {w : Rows X} (e : ∀ n i, i < L n → x n i = w n i) :
    Data L w := a.pack.congr fun n i hi ↦ congrArg code (e n i hi)

@[expose] public noncomputable def pair (a : Data L x) (b : Data L y) : Data L (fun n i ↦ (x n i,y n i)) :=
  a.pack.join b.pack

@[expose] public noncomputable def fst (a : Data L z) : Data L (fun n i ↦ (z n i).1) := by
  apply a.pack.left.congr
  intro n i _
  change (Nat.unpair (Nat.pair (code (z n i).1) (code (z n i).2))).1 = _
  rw [Nat.unpair_pair]

@[expose] public noncomputable def snd (a : Data L z) : Data L (fun n i ↦ (z n i).2) := by
  apply a.pack.right.congr
  intro n i _
  change (Nat.unpair (Nat.pair (code (z n i).1) (code (z n i).2))).2 = _
  rw [Nat.unpair_pair]

@[expose] public noncomputable def duplicate (a : Data L x) {D : ℕ → ℕ} (d : Term D) (p : ∀ n, 0 < D n) :
    Data (fun n ↦ L n*D n) (expand D x) := a.pack.duplicate d p

end Data

end MandelbrotArea.ArithmeticTerm
