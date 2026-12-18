module

public import MandelbrotArea.AntipodalVisits
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Crossing orientation at every antipodal equality

The return to the opposite point may be a later visit to the cycle.
After division by the dynamical derivative, each additional lap
multiplies the earlier contribution by the reciprocal multiplier
and adds the contribution from the first visit.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

@[expose] public def crossing (c : ℝ) (i j : ℕ) := (u c j+u c i)/d c j

variable {c : ℝ} {i j k n : ℕ}

namespace Opposite
variable (h : Opposite c i j)
include h

public lemma primitive (f : ∀ t, i < t → t < j → Q c t ≠ -Q c i) :
    Transverse.Post (c:ℂ) (j-1) (i-1) := by
  have a := h.pos
  have w := h.lt
  have l : i-1 < j-1 := by omega
  refine ⟨l.le,h.early,fun s t p u e ↦ ?_,h.cc,Transverse.bounded l h.cc⟩
  rw [crit_Q,crit_Q,Complex.ofReal_inj] at e
  have k := advance e (j-1-t)
  rw [show t+1+(j-1-t)=j by omega] at k
  rcases le_or_gt (s+1+(j-1-t)) i with v|v
  · exact h.never v k
  · exact f _ v (by omega) (k.trans h.equal)

public lemma positive_first (f : ∀ t, i < t → t < j → Q c t ≠ -Q c i) :
    0 < crossing c i j := by
  have t := (h.primitive f).positive
  rw [Nat.sub_add_cancel h.positive,Nat.sub_add_cancel h.pos] at t
  rw [crossing,div_eq_mul_one_div,one_div]
  rcases mul_pos_iff.mp t with t|t
  · exact mul_pos t.1 (inv_pos.mpr t.2)
  · exact mul_pos_of_neg_of_neg t.1 (inv_lt_zero.mpr t.2)

public lemma lap (z : Opposite c i n) (l : j < n) :
    Opposite c i (i+(n-j)) ∧
      crossing c i n = crossing c i j + (-(d c i / d c j))*crossing c i (i+(n-j)) := by
  have a := h.lt
  have k := h.extend (by omega : 0 < n-j)
  rw [Nat.add_sub_of_le l.le] at k
  have v : Opposite c i (i+(n-j)) :=
    ⟨h.pos,by omega,fun t p u ↦ z.nonzero t p (by omega),k.1.symm.trans z.equal⟩
  refine ⟨v,?_⟩
  have b := h.dyn h.positive le_rfl
  have d1 := z.dyn z.positive le_rfl
  have d2 := v.dyn v.positive le_rfl
  have r : -(d c i / d c j) = d c (i+(n-j))/d c n := by
    rw [← neg_div,div_eq_div_iff b d1]
    linarith [k.2.1]
  rw [r,crossing,crossing,crossing]
  field_simp
  linarith [k.2.2]

public lemma induction_bound (a : 0 < crossing c i j) (l : j ≤ n)
    (z : Opposite c i n) (f : ∀ t, i < t → t < j → Q c t ≠ -Q c i) :
    0 ≤ crossing c i n ∧ (-(d c i / d c j) ≤ 0 → crossing c i n ≤ crossing c i j) := by
  have p : -1 ≤ -(d c i / d c j) := by
    have u := (abs_div (d c i) (d c j)).trans_le (div_le_one_of_le₀ h.expand (abs_nonneg _))
    linarith [(abs_le.mp u).2]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases l.eq_or_lt with e|e
    · subst n; exact ⟨a.le,fun _ ↦ le_rfl⟩
    obtain ⟨v,m⟩ := h.lap z e
    have t : j ≤ i+(n-j) := by
      by_contra! b
      exact f _ v.lt b v.equal
    have s := ih _ (by have := h.lt; omega) t v
    rw [m]
    refine ⟨?_,fun k ↦ add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg k s.1)⟩
    rcases le_total 0 (-(d c i/d c j)) with k|k
    · exact add_nonneg a.le (mul_nonneg k s.1)
    · linarith [mul_le_mul_of_nonneg_right p s.1,s.2 k]

public theorem transverse : 0 < (u c j+u c i)*d c j := by
  classical
  have e : ∃ k, i < k ∧ Q c k = -Q c i := ⟨j,h.lt,h.equal⟩
  let n := Nat.find e
  have p : i < n ∧ Q c n = -Q c i := Nat.find_spec e
  have v : n ≤ j := Nat.find_min' e ⟨h.lt,h.equal⟩
  have z : Opposite c i n := ⟨h.pos,p.1,fun _ a l ↦ h.nonzero _ a (l.trans v),p.2⟩
  have f : ∀ t, i < t → t < n → Q c t ≠ -Q c i :=
    fun _ s u k ↦ Nat.find_min e u ⟨s,k⟩
  have b := (z.induction_bound (z.positive_first f) v h f).1
  have nz := h.dyn h.positive le_rfl
  have t := mul_nonneg b (sq_nonneg (d c j))
  rw [crossing,sq,← mul_assoc,div_mul_cancel₀ _ nz] at t
  exact lt_of_le_of_ne t (mul_ne_zero h.simple nz).symm

end Opposite

end RealBounds

end
end MandelbrotArea.Periods.Renorm
