module

public import MandelbrotArea.QuarticPack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact arbitrary level sizes with quartic errors

A quota is evaluated after subtracting the number of failed assignments.
At compilation time the seed remains free. The seed of the resulting
template is substituted only once the template is available.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic
noncomputable section


open Circuit.Test (join first last joined join_first join_last)
open ArithmeticTerm (truth digit Term)
open Atom (read)
variable {D n m s E v w u x y z b k : ℕ}

open ArithmeticTerm
variable {L D' B' s' n' : ℕ → ℕ} {a₀ b₀ u₀ v₀ x₀ y₀ : Rows ℕ}

@[expose] public def size_term (d : Term D') : Term (fun k ↦ size (D' k)) :=
  d.add (d.add (.const 2))

@[expose] public def bad_pack (a : Term s') (h : Term n') (b : Term B') (w : Pack L x₀) :
    Pack L (fun k j ↦ truth (bad (s' k) (n' k) (digit (B' k) (x₀ k j)))) := by
  have d := fst (fst a)
  have r := compute_pack d a b w
  have M := Term.add (.const 3) ((Term.const 20).mul (size_term d))
  have l := Pack.scalar w.len M
  have i := w.digit_of (Pack.const w.len 0) b
  exact (r.isZero.neg.and ((i.add (l.mul r)).eq (Pack.scalar w.len h))).pack

@[expose] public def missed_term (a : Term s') (h : Term n') :
    Term (fun k ↦ missed (s' k) (n' k)) := by
  have d := size_term (fst (fst a))
  have b := (Term.const 2).pow ((h.sub (.const 3)).div d)
  have i := Pack.scalar (Term.const 1) (b.pow d)
  refine (i.sum (fun k _ j ↦ truth (bad (s' k) (n' k)
    (digit (radix (dim (s' k)) (n' k)) j))) ?_).single
  intro E e p
  exact bad_pack a h b (Pack.columns e p i.len)

@[expose] public def quota (f : ℕ → ℕ) (s n : ℕ) := f n - missed s n

variable {f : ℕ → ℕ}

@[expose] public def correction (p : Term f) : Term (request (quota f)) :=
  let a := fst Term.input
  let h := ((snd Term.input).sub a).sub (.const 1)
  (p.comp h).sub (missed_term a h)

@[expose] public def diagonal (p : Term f) := template (correction p)

public theorem exact_levels (p : Term f) (h : Room f) (n : ℕ) :
    Counts (fun x ↦ level (diagonal p) x = n) (f n) := by
  have o : (diagonal p).Spec (quota f) := template_spec (correction p)
  have k := count_level o n
  have u : missed (diagonal p).seed n ≤ f n := by
    rcases lt_or_ge n 3 with a|a
    · rw [missed_zero _ a]
      exact Nat.zero_le _
    · exact (missed_bound _ _).trans (h n a)
  rwa [quota,Nat.sub_add_cancel u] at k

end
end MandelbrotArea.LatticeTheta.Quartic
