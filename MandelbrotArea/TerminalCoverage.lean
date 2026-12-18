module

public import MandelbrotArea.TerminalSlope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A bounded height range for possible obstructions

Only the final interval of positive slope is tested, and only
where the normalized return is separated from zero. All other
parts of this curvature test are automatic.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.RealBounds
noncomputable section

open ReturnJet
variable {c a t k : ℝ} {q : ℕ}

public structure Steep (k t a : ℝ) (q : ℕ) : Prop where
  track : Track t q
  tail : Terminal q a t
  height_min : -(86/3) < height q t
  height_max : height q t ≤ -(1/128)
  away : 1/64 < (a-t)*deriv (height q) a
  slope : 0 < deriv (height q) t
  failure : k*(deriv (height q) t)^2 < deriv (deriv (height q)) t

namespace Row
variable (r : Row c q)
include r

public theorem terminal (b : ∀ t ∈ Ioo c r.record.root, ¬ Steep k t r.record.root q) :
    ∀ t ∈ Ioo c r.record.root, Curvature (max k 216) q t := by
  apply terminal_curvature r.record.hit
  intro t ht y d
  rcases le_or_gt ((r.record.root-t)*deriv (height q) r.record.root) (1/64) with e|e
  · have u := r.record.hit.local_bounds (t := t)
      (by rw [abs_sub_comm,abs_of_pos (sub_pos.mpr ht.2)]; exact e)
    exact (le_abs_self _).trans (u.2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
  · have l : deriv (deriv (height q)) t ≤ k*(deriv (height q) t)^2 :=
      le_of_not_gt fun w ↦ b t ht ⟨r.along ⟨ht.1.le,ht.2⟩,y,
        (r.bound (Ioo_subset_Icc_self ht)).1,r.record.hit.height_away ht.2 y e.le,e,d,w⟩
    exact l.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

end Row

public theorem terminal_coverage (k : ℝ)
    (h : ∃ᶠ q in atTop, ∃ r : Row c q,
      ∀ t ∈ Ioo c r.record.root, ¬ Steep k t r.record.root q) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  apply frequent_curvature (show 0 < max k 216 from lt_max_of_lt_right (by norm_num))
  exact h.mono fun _ ⟨r,b⟩ ↦ ⟨r,r.terminal b⟩

public theorem obstruction (h : ¬ Ample (c:ℂ)) (k : ℝ) :
    ∀ᶠ q in atTop, ∀ r : Row c q, ∃ t ∈ Ioo c r.record.root, Steep k t r.record.root q := by
  by_contra! b
  exact h (terminal_coverage k b).2

end
end MandelbrotArea.Periods.Renorm.RealBounds
