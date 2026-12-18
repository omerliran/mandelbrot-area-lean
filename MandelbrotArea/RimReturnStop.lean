module

public import MandelbrotArea.RimReturnSign
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# The first obstruction in a short real continuation
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

open Records
variable {l r m : ℕ} {u : ℕ → ℝ}

/-- Strictly after x and up to the other endpoint y. -/
@[expose] public def Toward (x y z : ℝ) :=
  (x < z ∧ z ≤ y) ∨ (y ≤ z ∧ z < x)

namespace Toward
variable {x y w : ℝ}

public lemma square (a : Toward x y w) (v : x ≠ 0) (p : 0 ≤ x*y) :
    0 ≤ x*w ∧ Toward (x^2+t) (y^2+t) (w^2+t) := by
  rcases v.lt_or_gt with b|b
  · have d : y ≤ 0 := nonpos_of_mul_nonneg_right p b
    rcases a with ⟨f,g⟩|⟨f,g⟩
    · have c := g.trans d
      exact ⟨mul_nonneg_of_nonpos_of_nonpos b.le c,Or.inr
        ⟨by nlinarith only [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr g ) (add_nonpos c d)],by nlinarith only [mul_pos_of_neg_of_neg (sub_neg.mpr f ) (add_neg_of_neg_of_nonpos b c)]⟩⟩
    have c := g.trans b
    exact ⟨mul_nonneg_of_nonpos_of_nonpos b.le c.le,Or.inl
      ⟨by nlinarith only [mul_pos_of_neg_of_neg (sub_neg.mpr g) (add_neg_of_neg_of_nonpos b c.le)],
        by nlinarith only [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr f ) (add_nonpos c.le d)]⟩⟩
  have d : 0 ≤ y := nonneg_of_mul_nonneg_right p b
  rcases a with ⟨f,g⟩|⟨f,g⟩
  · exact ⟨mul_nonneg b.le (b.le.trans f.le),Or.inl ⟨add_lt_add_left
      (sq_lt_sq' (by linarith only [b,f]) f) t,add_le_add_left
      (pow_le_pow_left₀ (b.le.trans f.le) g 2) t⟩⟩
  exact ⟨mul_nonneg b.le (d.trans f),Or.inr ⟨add_le_add_left
    (pow_le_pow_left₀ d f 2) t,add_lt_add_left
    (sq_lt_sq' (by linarith only [b,d,f]) g) t⟩⟩

end Toward

@[expose] public def post (t : ℝ) (r j : ℕ) := Q t (r-j)

public lemma post_next (t : ℝ) (p : j < r) :
    post t r j = post t r (j+1)^2+t := by
  rw [post,post,show r-j = r-(j+1)+1 by omega,Q_next]

namespace Chain

public theorem stop_at (b : Chain q t u l r) (h : Shadow t q z)
    (s : r+1 < q) (p : u r ≤ t) :
    Chain q t (post t (r+1)) l (r+1) ∧
      ∀ j, l ≤ j → j ≤ r → Toward (mark q j t) (u j) (post t (r+1) j) := by
  have v (j : ℕ) (a : l ≤ j) (e : j ≤ r) :
      Toward (mark q j t) (u j) (post t (r+1) j) := by
    induction e using Nat.decreasingInduction with
    | self =>
      have e : post t (r+1) r = t := by
        simp [post,Q_next,Q_zero]
      rw [e]
      right
      refine ⟨p,?_⟩
      have f := mark_ne h (show r < q-1 by omega)
      rw [mark_step h (by omega)]
      linarith only [sq_pos_of_ne_zero f]
    | of_succ j v ih =>
      rw [post_next _ (by omega),mark_step h (by omega),b.next j a v]
      exact ((ih (by omega)).square (mark_ne h (by omega)) (b.side _ a v)).2
  refine ⟨⟨b.before.trans (Nat.le_succ _),s,fun j _ e ↦ post_next _ e,?_⟩,v⟩
  intro j a e
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|k
  · simp [post,Q_zero]
  exact ((v _ (by omega) k).square (t:=t) (mark_ne h (by omega)) (b.side j a k)).1

end Chain

end Inverse

end
end MandelbrotArea.Rigidity.Segment
