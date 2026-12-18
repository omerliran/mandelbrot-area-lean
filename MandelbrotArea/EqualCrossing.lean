module

public import MandelbrotArea.CrossingPrinciple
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
# Positive crossing of a repeated point

For equal visits, remove common steps until the two predecessor
points are opposite. Each step removed contributes a positive square.
We also transport the sign of the dynamical derivative up to the
first possible critical relation.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

variable {c a t : ℝ} {q i j : ℕ}

public lemma equal_transverse (p : 0 < i) (l : i < j)
    (free : ∀ k, 0 < k → k < j → Q c k ≠ 0)
    (e : Q c j = Q c i) : 0 < (u c j-u c i)*d c j := by
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    obtain _|j := j
    · omega
    obtain _|i := i
    · omega
    rw [Q_next,Q_next,add_left_inj,sq_eq_sq_iff_eq_or_eq_neg] at e
    have v : 0 < j := by omega
    have n := free j v (by omega)
    have w : 0 < i := by
      by_contra! h
      have z : i = 0 := by omega
      rw [z,Q_zero,neg_zero] at e
      exact n (e.elim id id)
    rw [u_next,u_next,d_next c v]
    have m := sq_pos_of_ne_zero n
    rcases e with e|e
    · have k := ih j (by omega) w (by omega) (fun _ f g ↦ free _ f (by omega)) e
      rw [← e]
      linarith [mul_pos m k]
    · have k : Opposite c i j := ⟨w,by omega,fun _ f g ↦ free _ f (by omega),e⟩
      rw [show Q c i = -Q c j by rw [e,neg_neg]]
      linarith [mul_pos m k.transverse]

public lemma Leg.d_sign_next (h : Leg c a q) (p : 0 < i)
    (l : i ≤ q+1) (v : t ∈ Ico c a) : 0 < d c i*d t i := by
  rcases eq_or_ne i 1 with e|e
  · simp [e,d_one]
  obtain _|i := i
  · omega
  have b : 0 < i := by omega
  rw [d_next _ b,d_next _ b]
  linarith [mul_pos (h.sign b (by omega) v) (h.d_sign b (by omega) v)]

public lemma Leg.extend (h : Leg c a q) (v : 0 < Q c (q+1)*Q a (q+1)) :
    Leg c a (q+1) := by
  refine ⟨h.lt,fun t ht i p l ↦ ?_⟩
  rcases l.eq_or_lt with e|e
  · subst i
    refine no_zero (b:=d c (q+1)) (continuous_Q _) v ?_ t ⟨ht.1,ht.2.le⟩
    intro x hx z
    have k : x ∈ Ico c a := ⟨hx.1.le,hx.2⟩
    have m : Hit x (q+1) := ⟨p,z,fun j b w ↦ h.free _ k _ b (by omega)⟩
    exact ⟨_,pos_trans m.positive (pos_swap (h.d_sign_next p le_rfl k)),diff x _⟩
  · exact h.free _ ht _ p (by omega)

namespace Row

variable (r : Row c q)
include r

public lemma extended (l : i < q) : Leg c r.record.root (q+i) := by
  induction i with
  | zero => exact r.record.leg
  | succ i ih =>
    apply (ih (by omega)).extend
    rw [show q+i+1=i+1+q by omega,(r.record.hit.repeated (Nat.succ_pos i)).1]
    exact pos_trans (r.signs_shift (Nat.succ_pos _) l) (r.record.same (Nat.succ_pos _) l)

public lemma twice : Leg c r.record.root (q+q-1) := by
  rw [show q+q-1=q+(q-1) by have := r.pos; omega]
  exact r.extended (by have := r.pos; omega)

end Row

end RealBounds

end
end MandelbrotArea.Periods.Renorm
