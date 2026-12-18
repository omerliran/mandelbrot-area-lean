module

public import MandelbrotArea.RecordFactor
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

/-!
# Controlling the signed derivative tests at the ends of return intervals
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Records
variable {n j l m r : ℕ} {X U V : ℕ → ℝ}

variable {A B : ℝ}

public lemma Good.of_bounds (a : 0 ≤ A) (h : A*B ≤ 2) (m : 0 ≤ mass q t l r)
    (j : 0 < D q n t * prefixD q n t →
      |moment q t l r| ≤ A * |prefixD q r t| * mass q t l r ∧
      |prefixD q r t| ≤ B * |prefixD q n t|) : Good q n t l r := by
  refine ⟨m,fun p ↦ ?_⟩
  obtain ⟨k,v⟩ := j p
  have y := abs_pos.mpr (right_ne_zero_of_mul (ne_of_gt p))
  apply (le_abs_self _).trans
  rw [abs_div,div_le_iff₀ y]
  refine k.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v a) m).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg m y.le)]

/-- The weighted sum for each interval can be estimated using only
the partial derivative sums through its right endpoint. -/
public structure Bounds (w : Row c q) (t A B : ℝ) : Prop where
  mass : ∀ l i r, r < q → Minimum (tags q w.record.root) l i r →
      0 ≤ total (forward q t) l (i+1) * total (reverse q t) i r
  localBound : ∀ l r, r < q → Step (tags q w.record.root) l r →
      0 < D q (q-1) t * prefixD q (q-1) t →
      |moment q t l r| ≤ A * |prefixD q r t| * Records.mass q t l r
  endBound : ∀ r, 0 < r → r < q → Low (tags q w.record.root) r →
      0 < D q (q-1) t * prefixD q (q-1) t →
      |prefixD q r t| ≤ B * |prefixD q (q-1) t|

public lemma Bounds.good {w : Row c q} (h : Bounds w t A B) (a : 0 ≤ A) (k : A*B ≤ 2)
    (s : r < q) (j : Step (tags q w.record.root) l r) :
    Good q (q-1) t l r := by
  apply Good.of_bounds a k (mass_nonneg (n := q-1) (by omega) j
    (fun _ _ _ _ d ↦ h.mass _ _ _ (by have := w.pos; omega) d))
  exact fun p ↦ ⟨h.localBound _ _ s j p,h.endBound _
    (lt_of_le_of_lt (Nat.zero_le _) j.lt) s j.right p⟩

public theorem coverage (p : ∃ᶠ q in atTop, ∃ w : Row c q, ∀ t ∈ Ioo c w.record.root,
    ∃ A B : ℝ, 0 ≤ A ∧ A*B ≤ 2 ∧ Bounds w t A B) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  apply sufficient
  refine p.mono ?_
  rintro q ⟨w,d⟩
  refine ⟨w,?_⟩
  intro l r j h t u
  obtain ⟨A,B,a,b,e⟩ := d _ u
  exact e.good a b j h

end Records

end
end MandelbrotArea.Rigidity.Segment
