module

public import MandelbrotArea.RealPullback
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
# A size estimate with no reversal assumption

The finite track conditions guarantee some symmetric extension. If the
second return stays on the same side as the first, the endpoint on the
opposite side already gives enough room, even for an arbitrarily small
extension.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

variable {c k x y : ℝ} {q : ℕ}

namespace Track
variable (r : Track c q)
include r

public lemma margin : ∃ k : ℝ, 1 < k ∧ ∀ i, 0 < i → i < q → k*|Q c q| ≤ far c q i := by
  by_cases a : 1 < q
  · obtain ⟨i,h,g⟩ := Finset.exists_min_image (Finset.Ico 1 q) (far c q)
      ⟨1,Finset.mem_Ico.mpr ⟨le_rfl,a⟩⟩
    obtain ⟨p,l⟩ := Finset.mem_Ico.mp h
    have t : |Q c q| < |Q c i| := by
      rcases r.sides p l with t|t
      · exact (t.trans_le (in_first _ _ _).1).trans_le (le_abs_self _)
      · exact lt_abs.mpr (Or.inr (by linarith [(in_first c q i).2]))
    have u := abs_pos.mpr r.nonzero
    refine ⟨far c q i / |Q c q|, (one_lt_div u).mpr (t.trans_le (le_max_left _ _)),?_⟩
    intro j v w
    rw [div_mul_cancel₀ _ u.ne']
    exact g j (Finset.mem_Ico.mpr ⟨v,w⟩)
  · exact ⟨2,by norm_num,fun i p l ↦ by omega⟩

omit r in
public lemma same_side (a : 1 < k) (h : 0 ≤ y*x) (l : |y| < |x|) (d : ℝ)
    (s : Controls d x y (-(k*x))) (p : 0 ≤ d) : d < 2 * |x| := by
  have v := (abs_nonneg y).trans_lt l
  have t : 0 < x*(x-y) := by nlinarith [sq_lt_sq.mpr l,sq_nonneg (x-y)]
  have w : 0 ≤ y*(x-y) := by
    have k1 := mul_le_mul_of_nonneg_left l.le (abs_nonneg y)
    rw [← abs_mul y x,abs_of_nonneg h,← sq,sq_abs] at k1
    linarith
  have u := s.1 (by linarith [mul_pos (by linarith : 0 < k) t] :
    0 ≤ (x-y)*(y- -(k*x)))
  have f : k*|x| ≤ |y- -(k*x)| := by
    have b : (k*x)^2 ≤ (y- -(k*x))^2 := by
      linarith [mul_nonneg (by linarith : 0 ≤ k) h,sq_nonneg y]
    rwa [sq_le_sq,abs_mul,abs_of_pos (by linarith : 0 < k)] at b
  have g : |x-y| ≤ |x| := by
    exact sq_le_sq.mp (by linarith [sq_nonneg y])
  have a1 : |x- -(k*x)| = (k+1)*|x| := by
    rw [show x- -(k*x)=(k+1)*x by ring,abs_mul,abs_of_pos (by linarith : 0 < k+1)]
  rw [a1] at u
  have b := mul_le_mul_of_nonneg_right g (show 0 ≤ (k+1)*|x| by positivity)
  have t1 := mul_le_mul_of_nonneg_left f p
  apply (mul_lt_mul_iff_left₀ (show 0 < k*|x| by positivity)).mp
  linarith [mul_pos (sub_pos.mpr a) (sq_pos_of_pos v)]

public lemma small (h : 0 ≤ Q c (q+q)*Q c q) :
    |Q c q| * ‖dyn (c:ℂ) (q-1)‖ < 2 := by
  obtain ⟨k,a,b⟩ := r.margin
  have z : Controls (weight c q q) (Q c q) (Q c (q+q)) (-(k*Q c q)) := by
    apply r.control r.pos le_rfl (r.symmetric a b)
    rcases le_total 0 (Q c q) with v|v
    · exact Or.inl (by rw [abs_of_nonneg v])
    · exact Or.inr (by rw [abs_of_nonpos v]; ring)
  have m := same_side a h r.closer _ z (by unfold weight; positivity)
  rw [weight] at m
  apply (mul_lt_mul_iff_left₀ (abs_pos.mpr r.nonzero)).mp
  linarith

public theorem upper : |Q c q| * ‖dyn (c:ℂ) (q-1)‖ < 86/3 := by
  rcases lt_or_ge (Q c (q+q)*Q c q) 0 with h|h
  · exact (r.derivative h).2
  · linarith [r.small h]

end Track

end RealBounds

end
end MandelbrotArea.Periods.Renorm
