module

public import MandelbrotArea.LauricellaBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The difference equation in the power
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

@[expose] public def factor (m : ℕ) (b d : ι → ℕ) :=
  ((m+total b d-1).factorial:ℝ) / ((m+1+dot b d).factorial * denom d)

public lemma coeff_diff (m : ℕ) (b d : ι → ℕ) :
    coeff (m+1) b d - coeff m b d =
      (((m:ℝ)+1)*count d + dot b d) * factor m b d := by
  by_cases p : d = 0
  · simp [p,count,dot]
  have hp : 0 < m+total b d := Nat.add_pos_right _ (total_pos p)
  have h : ((m+total b d).factorial:ℝ) =
      (m+total b d:ℝ) * ((m+total b d-1).factorial:ℝ) := by
    have g := Nat.factorial_succ (m+total b d-1)
    rw [Nat.sub_add_cancel hp] at g
    rw [g,Nat.cast_mul,Nat.cast_add]
  have hd := denom_pos d
  simp only [coeff,factor,ite_eq_right hp.ne',ite_eq_right (show m+1+total b d ≠ 0 by omega),
    show m+1+total b d-1=m+total b d by omega,h,
    show m+1+dot b d=m+dot b d+1 by omega,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  field_simp
  simp only [total,Nat.cast_add]
  ring

@[expose] public def piece (m : ℕ) (b : ι → ℕ) (c : ι → ℂ) (i : ι) (d : ι → ℕ) :=
  (((d i:ℝ)*(m+1+b i)*factor m b d:ℝ):ℂ) * mon c d

public lemma term_diff (m : ℕ) (b : ι → ℕ) (c : ι → ℂ) (d : ι → ℕ) :
    term (m+1) b c d - term m b c d = ∑ i, piece m b c i d := by
  simp only [term,piece,← Finset.sum_mul,← Complex.ofReal_sum,← sub_mul,
    ← Complex.ofReal_sub,coeff_diff]
  congr 3
  simp only [count,dot,Nat.cast_sum,Nat.cast_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

variable [DecidableEq ι]

@[expose] public def bump (i : ι) (d : ι → ℕ) := fun j ↦ d j + if i = j then 1 else 0

omit [Fintype ι] in
public lemma bump_inj (i : ι) : Injective (bump i) := by
  intro d e h
  exact funext fun j ↦ Nat.add_right_cancel (congrFun h j)

omit [Fintype ι] in
public lemma bump_range {i : ι} {d : ι → ℕ} (p : d i ≠ 0) : d ∈ range (bump i) := by
  refine ⟨update d i (d i - 1),funext fun j ↦ ?_⟩
  by_cases h : i = j
  · subst j
    simp [bump,Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.pos_of_ne_zero p))]
  · simp [bump,h,update_of_ne (Ne.symm h)]

public lemma mon_bump (c : ι → ℂ) (i : ι) (d : ι → ℕ) :
    mon c (bump i d) = mon c d * c i := by
  simp only [mon,bump,pow_add,Finset.prod_mul_distrib]
  simp

public lemma denom_bump (i : ι) (d : ι → ℕ) :
    denom (bump i d) = denom d * (d i+1) := by
  have e : ∀ j, ((bump i d j).factorial:ℝ) =
      ((d j).factorial:ℝ) * if i = j then (d j+1:ℝ) else 1 := by
    intro j
    by_cases p : i = j <;> simp [bump,p,Nat.factorial_succ,mul_comm]
  simp only [denom,e,Finset.prod_mul_distrib]
  simp

public lemma dot_bump (b : ι → ℕ) (i : ι) (d : ι → ℕ) :
    dot b (bump i d) = dot b d + b i := by
  simp [dot,bump,mul_add,Finset.sum_add_distrib,mul_ite]

public lemma total_bump (b : ι → ℕ) (i : ι) (d : ι → ℕ) :
    total b (bump i d) = total b d + 1 + b i := by
  simp [total,dot_bump,count,bump,Finset.sum_add_distrib,add_assoc,add_comm,add_left_comm]

public lemma piece_bump (m : ℕ) (b : ι → ℕ) (c : ι → ℂ) (i : ι) (d : ι → ℕ) :
    piece m b c i (bump i d) = c i * term (m+1+b i) b c d := by
  rw [piece,mon_bump,term,← mul_assoc,mul_comm (c i)]
  congr 2
  have hd := denom_pos d
  simp only [factor,coeff,total_bump,dot_bump,denom_bump,
    show m+(total b d+1+b i) = m+1+b i+total b d by omega,
    show m+1+(dot b d+b i) = m+1+b i+dot b d by omega,
    ite_eq_right (show m+1+b i+total b d≠0 by omega)]
  simp only [bump,ite_true,Nat.cast_add,Nat.cast_one]
  field_simp

end
end MandelbrotArea.Lauricella
