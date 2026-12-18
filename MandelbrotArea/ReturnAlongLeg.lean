module

public import MandelbrotArea.PersistentRecord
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
# The second return along the full interval to a real center

The shifted visits preserve their signs. The negative orientation at q
forces the same orientation at 2q after one more sign change. This
precludes a crossing at the opposite point.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

variable {c t : ℝ} {q i : ℕ}

namespace Row
variable (r : Row c q)
include r

public lemma second_sign : 0 < (Q c (q+q)+Q c q)*Q c q := by
  have e : 0 < (Y c q 2+1)*(Q c q)^2 :=
    mul_pos (by linarith [r.second_lower]) (sq_pos_of_ne_zero (r.nonzero _ r.pos))
  rw [Y,X,mul_two,add_mul,one_mul,sq,← mul_assoc,div_mul_cancel₀ _ (r.nonzero _ r.pos)] at e
  linarith

public lemma second_orientation : d c (q+q)*d c q < 0 := by
  have e : d c (1+q) < 0 := by
    rw [add_comm,d_next c r.pos]
    linarith [r.orientation]
  have t := compare_d r.pos (fun _ ↦ r.signs_shift) e.ne
  rw [mul_right_comm] at t
  exact neg_of_mul_pos_left t e.le

public lemma opposite_free (v : t ∈ Ico c r.record.root) :
    0 < (Q t (q+q)+Q t q)*d c (q+q) := by
  have a := r.pos
  have s : Up (fun x ↦ (Q x (q+q)+Q x q)*d c (q+q)) c r.record.root := by
    intro x hx e
    have k : x ∈ Ico c r.record.root := ⟨hx.1.le,hx.2⟩
    have m := r.twice.d_sign_next (by omega : 0 < q+q) (by omega) k
    have l := eq_neg_of_add_eq_zero_left <|
      (mul_eq_zero.mp e).resolve_right (left_ne_zero_of_mul m.ne')
    have b : Opposite x q (q+q) := by
      refine ⟨a,by omega,fun i p t ↦ ?_,l⟩
      rcases t.eq_or_lt with h|h
      · rw [h,l,neg_ne_zero]
        exact r.record.leg.free _ k q a le_rfl
      · exact r.twice.free _ k _ p (by omega)
    exact ⟨_,pos_trans b.transverse (pos_swap m),((diff x _).add (diff x _)).mul_const _⟩
  apply s.stays (((continuous_Q _).add (continuous_Q _)).mul continuous_const) _ v
  have e := pos_negative r.second_sign r.orientation
  have u := mul_pos_of_neg_of_neg e r.second_orientation
  apply pos_of_mul_pos_left _ (sq_nonneg (d c q))
  linarith

public lemma second_closer (v : t ∈ Ico c r.record.root) :
    |Q t (q+q)| < |Q t q| := by
  have s := compare_shift r.pos (r.record.leg.free _ v _ r.pos le_rfl)
    (fun _ ↦ r.persists_shift v)
  have k := pos_trans s (pos_swap (r.record.leg.d_sign r.pos le_rfl v))
  have m := pos_negative k (show d c q*d c (q+q) < 0 by rw [mul_comm]; exact r.second_orientation)
  have h := pos_negative (r.opposite_free v) (by rw [mul_comm]; exact m :
      d c (q+q)*(Q t (q+q)-Q t q) < 0)
  exact sq_lt_sq.mp (by linarith)

public lemma orientation_along (v : t ∈ Ico c r.record.root) : Q t q*d t q < 0 := by
  have k := pos_negative (pos_swap (r.record.leg.sign r.pos le_rfl v)) r.orientation
  rw [mul_comm] at k ⊢
  exact pos_negative (pos_swap (r.record.leg.d_sign r.pos le_rfl v)) k

end Row

end RealBounds

end
end MandelbrotArea.Periods.Renorm
