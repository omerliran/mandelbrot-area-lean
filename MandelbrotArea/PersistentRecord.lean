module

public import MandelbrotArea.EqualCrossing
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
# Preservation of critical distance comparisons

Compare the squares by taking one more iterate. On any parameter
interval with fixed itinerary through time j, distances i and j can
exchange order at most once. Thus every comparison with the q-th
visit persists up to the first center.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

variable {c a t : ℝ} {q i j : ℕ}

public lemma Leg.compare (h : Leg c a q) (l : i < j) (w : j ≤ q)
    (u₁ : 0 < (Q c (j+1)-Q c (i+1))*(Q a (j+1)-Q a (i+1)))
    (v : t ∈ Icc c a) :
    0 < (Q c (j+1)-Q c (i+1))*(Q t (j+1)-Q t (i+1)) := by
  have g := (continuous_Q (j+1)).sub (continuous_Q (i+1))
  have b := no_zero (b:=d c (j+1)) g u₁ (by
    intro x hx e
    have k : x ∈ Ico c a := ⟨hx.1.le,hx.2⟩
    have z := equal_transverse (Nat.succ_pos i) (Nat.succ_lt_succ l)
      (fun _ m s ↦ h.free x k _ m (by omega)) (sub_eq_zero.mp e)
    exact ⟨_,pos_trans z (pos_swap (h.d_sign_next (Nat.succ_pos j) (by omega) k)),
      (diff _ _).sub (diff _ _)⟩)
  let f := fun x ↦ Q x (j+1)-Q x (i+1)
  have k : Continuous fun x ↦ f c*f x := continuous_const.mul g
  have n : f c ≠ 0 := left_ne_zero_of_mul u₁.ne'
  by_contra! e
  obtain ⟨x,hx,z⟩ := intermediate_value_Icc' v.1 k.continuousOn
    (show (0:ℝ) ∈ Icc (f c*f t) (f c*f c) from ⟨e,mul_self_nonneg _⟩)
  exact mul_ne_zero n (b _ ⟨hx.1,hx.2.trans v.2⟩) z

public lemma farther_iff : |Q c i| < |Q c j| ↔ 0 < Q c (j+1)-Q c (i+1) := by
  rw [Q_next,Q_next,add_sub_add_right_eq_sub,sub_pos,sq_lt_sq]

public lemma Leg.closer (h : Leg c a q) (w : i ≤ q)
    (b : j ≤ q) (v : t ∈ Icc c a)
    (g : |Q c i| < |Q c j|) (k : |Q a i| < |Q a j|) : |Q t i| < |Q t j| := by
  rw [farther_iff] at g k ⊢
  rcases lt_trichotomy i j with l|l|l
  · exact pos_of_mul_pos_right (h.compare l b (mul_pos g k) v) g.le
  · simp [l] at g
  · have m := h.compare l w (by linarith [mul_pos g k]) v
    exact pos_of_mul_pos_right (by linarith : 0 <
      (Q c (j+1)-Q c (i+1))*(Q t (j+1)-Q t (i+1))) g.le

namespace Row
variable (r : Row c q)
include r

public lemma shifted (p : 0 < i) (l : i < q) : |Q c q| < |Q c (i+q)| := by
  rcases r.sides p l with h|h
  · exact (h.trans_le (in_last _ _ _).1).trans_le (le_abs_self _)
  · exact lt_abs.mpr (Or.inr (by linarith [(in_last c q i).2]))

public theorem persists (v : t ∈ Icc c r.record.root)
    (p : 0 < i) (w : i < q+q) (n : i ≠ q) : |Q t q| < |Q t i| := by
  have z := r.pos
  apply r.twice.closer (by omega) (by omega) v
  · rcases lt_or_gt_of_ne n with e|e
    · exact r.record.earlier _ p e
    · have x := r.shifted (by omega : 0 < i-q) (by omega)
      rwa [Nat.sub_add_cancel e.le] at x
  · rw [r.record.hit.vanishes,abs_zero,abs_pos]
    rcases lt_or_gt_of_ne n with e|e
    · exact r.record.hit.first _ p e
    · have x := (r.record.hit.repeated (by omega : 0 < i-q)).1
      rw [Nat.sub_add_cancel e.le] at x
      rw [x]
      exact r.record.hit.first _ (by omega) (by omega)

public theorem persists_shift (v : t ∈ Ico c r.record.root)
    (p : 0 < i) (l : i < q) : 0 < Q t (i+q)*Q t i :=
  pos_trans (pos_swap (r.twice.sign (by omega : 0 < i+q) (by omega) v))
    (pos_trans (r.signs_shift p l) (r.twice.sign p (by omega) v))

end Row

end RealBounds

end
end MandelbrotArea.Periods.Renorm
