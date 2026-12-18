module

public import MandelbrotArea.PackedSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A trace with unique digits

A sequence of natural numbers on a finite time interval is determined
by its initial value and a deterministic update. Pack the entire trace
in an integer and verify the conditions on adjacent digits.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

@[expose] public def digit (D w j : ℕ) := w / D^j % D

namespace word

variable {D L w : ℕ} {f : ℕ → ℕ}

public lemma read (p : 0 < D) (a : ∀ i < L, f i < D) (j : ℕ) (l : j < L) :
    digit D (word D L f) j = f j := by
  induction L generalizing f j with
  | zero => omega
  | succ L ih =>
    have b := a 0 (by omega)
    rw [split,digit]
    cases j with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b]
    | succ j =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ p,
        Nat.div_eq_of_lt b,zero_add]
      exact ih (f := fun k ↦ f (k+1)) (fun k hk ↦ a _ (by omega)) j (by omega)

public lemma recover (p : 0 < D) (l : w < D^L) : word D L (digit D w) = w := by
  induction L generalizing w with
  | zero => rw [pow_zero] at l; rw [zero]; omega
  | succ L ih =>
    have e : (fun i ↦ digit D w (i+1)) = digit D (w/D) := by
      funext i
      rw [digit,digit,pow_succ',Nat.div_div_eq_div_mul]
    have s : w/D < D^L := (Nat.div_lt_iff_lt_mul p).mpr (by rwa [← pow_succ])
    rw [split,e,ih s,digit,pow_zero,Nat.div_one,mul_comm (w/D),Nat.mod_add_div]

end word

/-- A coordinate is the starting value. Consecutive coordinates must
pass an equality test, including the last transition. -/
@[expose] public def Trace (f : ℕ → ℕ) (x D w q : ℕ) :=
  digit D w 0 = x ∧ ∀ i < q, digit D w (i+1) = f (digit D w i)

public theorem trace_eq {f : ℕ → ℕ} {x D w q : ℕ} (p : 0 < D)
    (b : ∀ i < q+1, f^[i] x < D) (k : w < D^(q+1)) :
    Trace f x D w q ↔ w = word D (q+1) (fun i ↦ f^[i] x) := by
  constructor
  · intro h
    have r (i) (hi : i < q+1) : digit D w i = f^[i] x := by
      induction i with
      | zero => exact h.1
      | succ i ih => rw [h.2 i (by omega),ih (by omega),iterate_succ_apply']
    exact (word.recover p k).symm.trans (word.congr r)
  · rintro rfl
    have e := word.read (f := fun i ↦ f^[i] x) p b
    exact ⟨e 0 (by omega),fun i hi ↦ by rw [e _ (by omega),e _ (by omega),iterate_succ_apply']⟩

public theorem trace_value {f : ℕ → ℕ} {x D q : ℕ} (p : 0 < D)
    (b : ∀ i < q+1, f^[i] x < D) :
    (∑ w ∈ range (D^(q+1)), truth (Trace f x D w q) * digit D w q) = f^[q] x := by
  let m := word D (q+1) (fun i ↦ f^[i] x)
  have k := word.bound (f := fun i ↦ f^[i] x) b
  rw [sum_eq_single_of_mem m (mem_range.mpr k)]
  · rw [truth_true ((trace_eq p b k).mpr rfl),one_mul]
    exact word.read p b q (by omega)
  · intro w hw z
    rw [truth_false (mt (trace_eq p b (mem_range.mp hw)).mp z),zero_mul]

variable {L D : ℕ → ℕ} {x y q : Rows ℕ}

@[expose] public noncomputable def Pack.digit_of (a : Pack L x) (b : Pack L y) (d : Term D) :
    Pack L (fun n i ↦ digit (D n) (x n i) (y n i)) :=
  (a.div (b.power d)).mod (Pack.scalar a.len d)

@[expose] public def MapsRows (f : ℕ → ℕ) :=
  ∀ {L : ℕ → ℕ} {x : Rows ℕ}, Pack L x → Pack L (fun n i ↦ f (x n i))

@[expose] public noncomputable def Pack.trace_of {f : ℕ → ℕ} (m : MapsRows f)
    (a : Pack L x) (b : Pack L y) (d : Term D) (v : Pack L q) :
    Test L (fun n i ↦ Trace f (x n i) (D n) (y n i) (q n i)) := by
  have u := (b.digit_of (Pack.const a.len 0) d).eq a
  apply u.and
  apply Test.all v (fun n i j ↦ digit (D n) (y n i) (j+1) = f (digit (D n) (y n i) j))
  intro E e p
  have w := b.duplicate e p
  have j := Pack.columns e p a.len
  exact (w.digit_of (j.add (Pack.const j.len 1)) d).eq (m (w.digit_of j d))

@[expose] public noncomputable def Pack.steps {f : ℕ → ℕ} (m : MapsRows f)
    (a : Pack L x) (v : Pack L q) (d : Term D) (p : ∀ n, 0 < D n)
    (b : ∀ n i, i < L n → ∀ j < q n i + 1, f^[j] (x n i) < D n) :
    Pack L (fun n i ↦ f^[q n i] (x n i)) := by
  have s := (v.add (Pack.const a.len 1)).power d
  let g := fun n i w ↦ truth (Trace f (x n i) (D n) w (q n i)) * digit (D n) w (q n i)
  have r : Pack L (fun n i ↦ ∑ w ∈ range (D n ^ (q n i+1)), g n i w) := by
    apply s.sum
    intro E e t
    have u := a.duplicate e t
    have y := Pack.columns e t a.len
    have j := v.duplicate e t
    exact (Pack.trace_of m u y d j).pack.mul (y.digit_of j d)
  exact r.congr fun n i hi ↦ trace_value (p n) (b _ _ hi)

end MandelbrotArea.ArithmeticTerm
