module

public import MandelbrotArea.RealRenormalization
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The real cross-ratio estimate

Compare the three secant lengths to the derivative at one end.
The inequality for squaring factors as a product of two
differences with the same sign. Intermediate lengths cancel
when composing two inequalities.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

@[expose] public def Ordered (x y z : ℝ) := (x < y ∧ y < z) ∨ (z < y ∧ y < x)

@[expose] public def Triple (x y z a b c D : ℝ) :=
  D * |y-x| * |z-x| * |c-b| ≤ |b-a| * |c-a| * |z-y|

variable {x y z a b c s t u D E : ℝ} {f : ℝ → ℝ} {I : Set ℝ}

namespace Ordered
variable (h : Ordered x y z)
include h

public lemma gaps : 0 < |y-x| ∧ 0 < |z-x| ∧ 0 < |z-y| := by
  rcases h with ⟨v,w⟩|⟨v,w⟩ <;>
    exact ⟨abs_pos.mpr (by linarith),abs_pos.mpr (by linarith),abs_pos.mpr (by linarith)⟩

public lemma shorter : |z-y| ≤ |z-x| := by
  rcases h with ⟨v,w⟩|⟨v,w⟩
  · rw [abs_of_pos (sub_pos.mpr w),abs_of_pos (sub_pos.mpr (v.trans w))]
    linarith
  · rw [abs_of_neg (sub_neg.mpr v),abs_of_neg (sub_neg.mpr (v.trans w))]
    linarith

public lemma reverse (l : StrictAntiOn f I) (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    Ordered (f x) (f y) (f z) := by
  rcases h with ⟨v,w⟩|⟨v,w⟩
  · exact Or.inr ⟨l hy hz w,l hx hy v⟩
  · exact Or.inl ⟨l hy hx w,l hz hy v⟩

public lemma square (p : 0 < x) (q : 0 < y) (r : 0 < z) : Ordered (x^2) (y^2) (z^2) := by
  rcases h with ⟨v,w⟩|⟨v,w⟩
  · exact Or.inl ⟨pow_lt_pow_left₀ v p.le (by decide),pow_lt_pow_left₀ w q.le (by decide)⟩
  · exact Or.inr ⟨pow_lt_pow_left₀ v r.le (by decide),pow_lt_pow_left₀ w q.le (by decide)⟩

public lemma quadratic (p : 0 < x) (q : 0 < y) (r : 0 < z) :
    Triple x y z (x^2) (y^2) (z^2) (2*x) := by
  have k : 2*x*(z+y) ≤ (y+x)*(z+x) := by
    rcases h with ⟨v,w⟩|⟨v,w⟩
    · linarith [mul_nonneg (sub_nonneg.mpr v.le) (sub_nonneg.mpr (v.trans w).le)]
    · linarith [mul_nonneg (sub_nonneg.mpr w.le) (sub_nonneg.mpr (v.trans w).le)]
  unfold Triple
  rw [sq_sub_sq,sq_sub_sq,sq_sub_sq,abs_mul,abs_mul,abs_mul,
    abs_of_pos (add_pos r q),abs_of_pos (add_pos q p),abs_of_pos (add_pos r p)]
  linarith [mul_le_mul_of_nonneg_right k (show 0 ≤ |y-x| * |z-x| * |z-y| by positivity)]

end Ordered

namespace Triple

public lemma compose (one : Triple x y z a b c D) (two : Triple a b c s t u E)
    (q : 0 < E) (l : Ordered a b c) :
    Triple x y z s t u (D*E) := by
  unfold Triple at *
  obtain ⟨h,i,j⟩ := l.gaps
  have r := mul_le_mul one two (by positivity) (by positivity)
  apply (mul_le_mul_iff_left₀ (show 0 < |b-a| * |c-a| * |c-b| by positivity)).mp
  linarith

public lemma neg (l : Triple x y z a b c D) : Triple x y z (-a) (-b) (-c) D := by
  simpa only [Triple,neg_sub_neg,abs_sub_comm a b,abs_sub_comm a c,abs_sub_comm b c] using l

public lemma estimate (l : Triple x y z a b c D) (v : Ordered x y z) :
    D * |y-x| * |c-b| ≤ |b-a| * |c-a| := by
  unfold Triple at l
  apply (mul_le_mul_iff_left₀ v.gaps.2.1).mp
  linarith [mul_le_mul_of_nonneg_left v.shorter (show 0 ≤ |b-a| * |c-a| by positivity)]

end Triple

end
end MandelbrotArea.Periods.Doubling
