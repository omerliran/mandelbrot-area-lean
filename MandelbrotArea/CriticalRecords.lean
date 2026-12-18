module

public import MandelbrotArea.PositiveCrossing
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
# Strict records and orientation on the real critical orbit

At every real level, the critical return sets a strict record and has
the sign opposite the dynamical derivative. The same test makes sense
without any renormalizability assumption.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

public structure StrictRecord (c : ℝ) (q : ℕ) : Prop where
  pos : 0 < q
  negative : c < 0
  earlier : ∀ i, 0 < i → i < q → |Q c q| < |Q c i|
  orientation : Q c q*d c q < 0

variable {a b c x y z : ℝ} {q i j : ℕ}

public lemma pos_trans (a : 0 < x*y) (b : 0 < y*z) : 0 < x*z := by
  have v := mul_pos a b
  rw [show x*y*(y*z) = x*z*y^2 by ring] at v
  exact pos_of_mul_pos_left v (sq_nonneg _)

public lemma pos_negative (a : 0 < x*y) (b : y*z < 0) : x*z < 0 := by
  have t := pos_trans a (show 0 < y*(-z) by rw [mul_neg]; exact neg_pos.mpr b)
  rwa [mul_neg,neg_pos] at t

public lemma pos_swap (a : 0 < x*y) : 0 < y*x := by rwa [mul_comm]

public lemma sum_sign (h : 0 < x*y) : 0 < (x+y)*x := by nlinarith [sq_nonneg x]

public lemma Q_shift (c : ℝ) (i j : ℕ) :
    Q c (i+1+j)-Q c (i+1) = (Q c (i+j)+Q c i)*(Q c (i+j)-Q c i) := by
  rw [Nat.succ_add,Q_next,Q_next]
  ring

public lemma compare_shift (p : 0 < i) (v : Q c j ≠ 0)
    (h : ∀ l, 0 < l → l < i → 0 < Q c (l+j)*Q c l) :
    0 < (Q c (i+j)-Q c i)*d c i := by
  induction i,p using Nat.le_induction with
  | base =>
    rw [d_one,mul_one,show 1+j=j+1 by omega,Q_next,show Q c 1=c by simp [Q,quad]]
    linarith [sq_pos_of_ne_zero v]
  | succ i p ih =>
    rw [Q_shift,d_next _ p]
    have k := ih (fun l a b ↦ h l a (by omega))
    have s := pos_trans (sum_sign (h _ p (by omega))) (h _ p (by omega))
    linarith [mul_pos s k]

public lemma compare_d (p : 0 < i)
    (h : ∀ l, 0 < l → l < i → 0 < Q c (l+j)*Q c l) :
    d c (1+j) ≠ 0 → 0 < d c (i+j)*d c (1+j)*d c i := by
  intro a
  induction i,p using Nat.le_induction with
  | base => rw [d_one,mul_one,← sq]; exact sq_pos_of_ne_zero a
  | succ i p ih =>
    have s := ih (fun l a l1 ↦ h l a (by omega))
    rw [Nat.succ_add,d_next _ (by omega : 0 < i+j),d_next _ p]
    linarith [mul_pos (h i p (by omega)) s]

namespace Row
variable (r : Row c q)
include r

public lemma signs_shift (p : 0 < i) (l : i < q) : 0 < Q c (i+q)*Q c i := by
  rcases r.sides p l with t|t
  · have h := (abs_nonneg _).trans_lt t
    exact mul_pos (h.trans_le (in_last _ _ _).1) (h.trans_le (in_first _ _ _).1)
  · have h := t.trans_le (neg_nonpos.mpr (abs_nonneg _))
    exact mul_pos_of_neg_of_neg (lt_of_le_of_lt (in_last _ _ _).2 h)
      (lt_of_le_of_lt (in_first _ _ _).2 h)

public lemma orientation : Q c q*d c q < 0 := by
  have k := compare_shift r.pos (r.nonzero q r.pos) (fun _ ↦ r.signs_shift)
  have h := r.second_upper
  rw [Y,X,mul_two,div_neg_iff] at h
  rcases h with h|h
  · exact mul_neg_of_neg_of_pos h.2 (pos_of_mul_pos_right k (by linarith [h.1,h.2]))
  · exact mul_neg_of_pos_of_neg h.2 (neg_of_mul_pos_right k (by linarith [h.1,h.2]))

public theorem record : StrictRecord c q := by
  have a : Row c 1 := ⟨r.infinite,Or.inl rfl⟩
  refine ⟨r.pos,by simpa [d_one,Q,quad] using a.orientation,fun i p l ↦ ?_,r.orientation⟩
  have h : HasLevel (c:ℂ) q := r.level.resolve_left (by omega)
  rw [← Q_norm,← Q_norm]
  exact Doubling.strict_visits r.infinite h dvd_rfl fun v ↦ l.not_ge (Nat.le_of_dvd p v)

end Row

public lemma StrictRecord.nonzero (r : StrictRecord c q) (p : 0 < i) (l : i ≤ q) :
    Q c i ≠ 0 := by
  rcases l.eq_or_lt with t|t
  · subst i
    exact left_ne_zero_of_mul r.orientation.ne
  · exact abs_pos.mp ((abs_nonneg _).trans_lt (r.earlier _ p t))

end RealBounds

end
end MandelbrotArea.Periods.Renorm
