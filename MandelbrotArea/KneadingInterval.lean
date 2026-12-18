module

public import MandelbrotArea.IntervalScale
public import MandelbrotArea.Recognition
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Entire intervals of real parameters with a common sign prefix

Once the signs agree, positive crossing at first centers prevents
an intermediate zero. Comparisons of absolute values of two critical
returns then extend across the same interval.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Kneading
noncomputable section


open RealBounds
variable {a c x y z : ℝ} {q i j n k m : ℕ}

@[expose] public def Agree (x y : ℝ) (n : ℕ) :=
  ∀ i : ℕ, 0 < i → i ≤ n → 0 < Q x i * Q y i

@[expose] public def Same (x y : ℝ) := ∀ i : ℕ, 0 < i → 0 < Q x i * Q y i

public lemma Agree.symm (a : Agree x y n) : Agree y x n :=
  fun i p l ↦ pos_swap (a i p l)

public lemma Agree.mono (a : Agree x y n) (u : m ≤ n) : Agree x y m :=
  fun i p l ↦ a i p (l.trans u)

public lemma Agree.leg (a : Agree x y n) (v : x < y) : Leg x y n := by
  induction n with
  | zero => exact ⟨v,fun _ _ _ p l ↦ by omega⟩
  | succ n ih => exact (ih (a.mono (Nat.le_succ _))).extend (a _ (Nat.succ_pos _) le_rfl)

public lemma Agree.through (a : Agree x y n) (u : z ∈ uIcc x y) : Agree x z n := by
  intro j p l
  rcases lt_trichotomy x y with v|e|v
  · rw [uIcc_of_le v.le] at u
    rcases u.2.eq_or_lt with s|s
    · rw [s]; exact a j p l
    exact (a.leg v).sign p l ⟨u.1,s⟩
  · subst y
    have b : z=x := by simpa using u
    exact b.symm ▸ a j p l
  · rw [uIcc_of_ge v.le] at u
    rcases u.2.eq_or_lt with s|s
    · rw [s]
      exact mul_self_pos.mpr (left_ne_zero_of_mul (a j p l).ne')
    exact pos_trans (a j p l) ((a.symm.leg v).sign p l ⟨u.1,s⟩)

public lemma Agree.closer (a : Agree x y n) (u : z ∈ uIcc x y)
    (w : i ≤ n) (t : j ≤ n) (h : |Q x i| < |Q x j|) (k : |Q y i| < |Q y j|) :
    |Q z i| < |Q z j| := by
  rcases lt_trichotomy x y with v|e|v
  · rw [uIcc_of_le v.le] at u
    exact (a.leg v).closer w t u h k
  · subst y
    have b : z=x := by simpa using u
    exact b.symm ▸ h
  · rw [uIcc_of_ge v.le] at u
    exact (a.symm.leg v).closer w t u k h

public lemma row_shift (r : Row x q) (p : 0 < i) (l : i < q) (k : ℕ) :
    0 < Q x (i+q*k) * Q x i := by
  have a := r.nonzero i p
  have b := r.nonzero (i+q*k) (by omega)
  rcases r.signs p l with h|h
  · have d := h 0
    simp only [mul_zero,add_zero] at d
    exact mul_pos (lt_of_le_of_ne (h k) b.symm) (lt_of_le_of_ne d a.symm)
  have d := h 0
  simp only [mul_zero,add_zero] at d
  exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (h k) b) (lt_of_le_of_ne d a)

end
end MandelbrotArea.Periods.Renorm.Kneading
