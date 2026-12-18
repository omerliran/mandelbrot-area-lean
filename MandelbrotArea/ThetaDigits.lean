module

public import MandelbrotArea.ThetaSeries
public import MandelbrotArea.DirectPrograms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Four arithmetic sequences in a single polynomial

Reserve one unit from each target for the geometric sequence
2^(n+1). Placing the four resulting increments in residues modulo
four allows recovery by evaluation at fourth roots divided by four.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


open ArithmeticTerm PureZeta

variable {f : ℕ → ℕ} {S : ℝ}

@[expose] public def digits (f : ℕ → ℕ) (k : ℕ) :=
  extra (reduce f 1) k + 2^(k+1)

@[expose] public def digits_term (p : MapsRows f) : Term (digits f) :=
  (extra_term (subtract_map p 1)).add ((Term.const 2).pow (Term.input.add (.const 1)))

public theorem digits_sum (a : Below f S) (p : 1 < S) :
    HasSum (jump (digits f)) S := by
  have u := a.subtract 1 (by simpa)
  have v := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (1/2)
  have r := (increments u.limit u.bound).add v
  rw [show S - (1:ℕ) + (1/2)*(1-1/2)⁻¹ = S by push_cast; ring] at r
  apply r.congr_fun
  intro k
  rw [jump,jump,digits,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_div,← pow_succ',
    show (1:ℝ)/2 = 2/4 by norm_num,div_pow]

@[expose] public def multiplex (F : Fin 4 → ℕ → ℕ) (n : ℕ) :=
  let k := (n-3)/4
  let j := Fin.ofNat 4 (n-3)
  if n < 3 then 0 else 4^(3*k+j.val+2)*digits (F j) k

public lemma multiplex_eq (F : Fin 4 → ℕ → ℕ) (k : ℕ) (j : Fin 4) :
    multiplex F (k*4+j.val+3) = 4^(3*k+j.val+2)*digits (F j) k := by
  have q := (Nat.divModEquiv 4).apply_symm_apply (k,j)
  have r : (k*4+j.val)/4 = k := congrArg Prod.fst q
  have t : Fin.ofNat 4 (k*4+j.val) = j := congrArg Prod.snd q
  simp only [multiplex,Nat.add_sub_cancel,r,t,ite_eq_right (show ¬ k*4+j.val+3 < 3 by omega)]

public lemma room (F : Fin 4 → ℕ → ℕ) : Room (multiplex F) := by
  intro n u
  obtain ⟨⟨k,j⟩,e⟩ := (Nat.divModEquiv 4).symm.surjective (n-3)
  change k*4+j.val = n-3 at e
  rw [show n = k*4+j.val+3 by omega,multiplex_eq,Nat.add_sub_cancel]
  apply le_trans _ (Nat.le_mul_of_pos_right _ (show 0 < digits (F j) k by
    unfold digits
    positivity))
  change 2^(k*4+j.val) ≤ ((2:ℕ)^2)^(3*k+j.val+2)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable {F : Fin 4 → ℕ → ℕ}

@[expose] public def pick {j k : ℕ → ℕ} (a : Term j) (b : Term k) (t : ∀ r, Term (F r)) :
    Term (fun n ↦ F (Fin.ofNat 4 (j n)) (k n)) := by
  have x := (Pack.scalar (Term.const 1) a).mod (Pack.const (Term.const 1) 4)
  let c := Pack.const x.len
  let u (i) := Pack.scalar x.len ((t i).comp b)
  apply ((x.isZero.select (u 0) ((x.eq (c 1)).select (u 1)
    ((x.eq (c 2)).select (u 2) (u 3)))).single).congr
  intro n
  change (if (Fin.ofNat 4 (j n)).val = 0 then F 0 (k n) else
    if (Fin.ofNat 4 (j n)).val = 1 then F 1 (k n) else
    if (Fin.ofNat 4 (j n)).val = 2 then F 2 (k n) else F 3 (k n)) = _
  generalize Fin.ofNat 4 (j n) = i
  fin_cases i <;> rfl

@[expose] public def multiplex_term (a : ∀ r, MapsRows (F r)) : Term (multiplex F) := by
  have i := Term.input
  have j := i.sub (.const 3)
  have k := j.div (.const 4)
  have m := ((Term.const 3).mul k).add (j.mod (.const 4))
  have v := ((Term.const 4).pow (m.add (.const 2))).mul
    (pick (F:=fun r ↦ digits (F r)) j k (fun r ↦ digits_term (a r)))
  have e := (Pack.scalar (Term.const 1) i).lt (Pack.const (Term.const 1) 3)
  exact (e.select (Pack.const e.len 0) (Pack.scalar e.len v)).single

end
end MandelbrotArea.LatticeTheta
