module

public import MandelbrotArea.ReturnOrder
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
# The first two critical returns at every real level

Normalize the first return to one. All deeper returns force reversal of
the order and force the second return strictly between minus one and
zero. In particular the entire central orbit is bounded by its first
positive-time radius.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

namespace Row

variable {c : ℝ} {q i : ℕ} (r : Row c q)

public lemma zero (a : ℝ) (n : ℕ) : Y a n 0 = 0 := by simp [Y,X,Q_zero]

include r

public lemma one : Y c q 1 = 1 := by
  simp only [Y,X,mul_one,div_self (r.nonzero q r.pos)]

public lemma later (k : ℕ) (h : 0 < k) : ∃ n, k < n ∧ |Y c q n| < |Y c q k| := by
  obtain ⟨n,a,b⟩ := r.deeper k
  exact ⟨n,a,b k h le_rfl⟩

public lemma reverse (i k : ℕ) (h : |Y c q i| ≤ |Y c q k|) :
    Y c q (k+1) ≤ Y c q (i+1) := by
  rcases r.returns with a|a
  · have b (n : ℕ) : 1 ≤ Y c q (n+1) := by
      simpa only [r.one,zero,abs_zero,zero_add] using a 0 n (by simp [zero])
    obtain ⟨n,t,l⟩ := r.later 1 (by decide)
    rw [r.one,abs_one] at l
    have m := b (n-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at m
    exact False.elim (m.not_gt ((le_abs_self _).trans_lt l))
  · exact a i k h

public lemma upper (k : ℕ) : Y c q (k+1) ≤ 1 := by
  simpa only [r.one,zero_add] using r.reverse 0 k (by rw [zero,abs_zero]; positivity)

public lemma second_lower : -1 < Y c q 2 := by
  by_contra! l
  have a (n : ℕ) (p : 1 ≤ n) : 1 ≤ |Y c q n| := by
    induction n,p using Nat.le_induction with
    | base => rw [r.one,abs_one]
    | succ n _ ih =>
      have t : Y c q (n+1) ≤ Y c q 2 := r.reverse 1 n (by rw [r.one,abs_one]; exact ih)
      exact (le_abs.mpr (Or.inr (by linarith)))
  obtain ⟨n,p,h⟩ := r.later 1 (by decide)
  rw [r.one,abs_one] at h
  exact h.not_ge (a n p.le)

public lemma second_upper : Y c q 2 < 0 := by
  by_contra! l
  have a (n : ℕ) : Y c q 2 ≤ Y c q (n+1) := by
    induction n with
    | zero => simpa only [r.one,zero_add] using r.upper 1
    | succ n ih =>
      apply r.reverse _ 1
      rw [abs_of_nonneg (l.trans ih),r.one,abs_one]
      exact r.upper _
  obtain ⟨n,t,h⟩ := r.later 2 (by decide)
  rw [abs_of_nonneg l] at h
  have b := a (n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at b
  linarith [le_abs_self (Y c q n)]

public lemma controlled (k : ℕ) : |Y c q k| ≤ 1 := by
  induction k with
  | zero => rw [zero,abs_zero]; norm_num
  | succ k ih =>
    refine abs_le.mpr ⟨r.second_lower.le.trans ?_,r.upper k⟩
    exact r.reverse k 1 (by rw [r.one,abs_one]; exact ih)

public theorem radius (k : ℕ) : |Q c (q*k)| ≤ |Q c q| := by
  have a := r.controlled k
  rw [Y,X,abs_div,div_le_iff₀ (abs_pos.mpr (r.nonzero q r.pos)),one_mul] at a
  exact a

public theorem turn :
    |Q c q| < |Q c (q+q) - Q c q| ∧ |Q c (q+q) - Q c q| < 2*|Q c q| := by
  have p : 0 < |Q c q| := abs_pos.mpr (r.nonzero q r.pos)
  have e : Y c q 2-1 = (Q c (q+q)-Q c q)/Q c q := by
    rw [Y,X,mul_two,sub_div,div_self (r.nonzero q r.pos)]
  have t : 1 < |Y c q 2-1| ∧ |Y c q 2-1| < 2 := by
    rw [abs_of_neg (by linarith [r.second_upper] : Y c q 2-1 < 0)]
    constructor <;> linarith [r.second_upper,r.second_lower]
  rw [e,abs_div,lt_div_iff₀ p,div_lt_iff₀ p,one_mul] at t
  exact t

end Row

end RealBounds

end
end MandelbrotArea.Periods.Renorm
