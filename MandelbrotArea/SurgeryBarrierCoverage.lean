module

public import MandelbrotArea.SurgeryBarrierLate
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Coverage from zeros anywhere in the derivative component
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Barrier

open Visits

variable {u d e K α β' : ℝ} {Q : ℝ → ℂ} {Z : List ℝ}
  {F G : ℂ → ℂ}

open Sublevel

open scoped Classical

/-- In the absence of coverage, weighted counts must outgrow every
fixed multiple of the logarithmic drop in derivative. -/
public theorem obstruction (s : c ∉ attracting) (d : ¬Ample c)
    (p : 0 < t) (b : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ‖dyn c n‖ < B →
      t * Real.log (B/‖dyn c n‖) ≤ 2 * total c n B := by
  obtain ⟨N,h⟩ := eventually_atTop.mp (Terminal.late d (sq_pos_of_pos p))
  filter_upwards [old s p b N,eventually_gt_atTop 0] with n k y v
  by_contra! e
  obtain ⟨V,g,l⟩ := contact s y v p e
  exact l.asymm (h (period V) (k e V g).le V dvd_rfl)

public theorem coverage (s : c ∉ attracting) (p : 0 < t) (b : 0 < B)
    (h : ∃ᶠ n : ℕ in atTop, ‖dyn c n‖ < B ∧
      2 * total c n B < t * Real.log (B/‖dyn c n‖)) :
    Ample c := by
  by_contra d
  obtain ⟨_,⟨g,m⟩,v⟩ := (h.and_eventually (obstruction s d p b)).exists
  exact m.not_ge (v g)

end Barrier

end
end MandelbrotArea.Periods.Surgery
