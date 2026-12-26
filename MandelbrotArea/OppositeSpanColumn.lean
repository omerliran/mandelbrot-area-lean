module

public import MandelbrotArea.OppositeSpanBasic
public import MandelbrotArea.OppositeSpanCoord
public import MandelbrotArea.OppositeSpanChange
public import MandelbrotArea.OppositeSpanRange
import MandelbrotArea.ShoreStripLid
import Mathlib.Order.Interval.Set.Disjoint

/-!
# The opposite ideal interval on the negative real axis
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {J B : Set ℂ} {L₀ R₀ L₁ R₁ L₂ R₂ : ℂ} {p q k p₁ q₁ a₀ : ℝ}

public theorem Opposite.line (h : Opposite L₀ R₀ L₁ R₁ p q k)
    (a : Oriented J L₁ R₁) (t : ℝ) :
    source L₀ R₀ (-(t:ℂ)) ∈ J ↔ t ∈ Ioo p q := by
  by_cases e : t = p
  · subst t
    rw [← h.right, h.first.undo h.apart.symm]
    exact iff_of_false a.right_mem.2 (fun m => lt_irrefl p m.1)
  have v : 0 ≤ (-(t:ℂ)).im := by simp
  have n : source L₀ R₀ (-(t:ℂ)) ≠ R₁ := by
    intro eq
    have u := h.first.back v
    rw [eq, h.right, neg_inj, Complex.ofReal_inj] at u
    exact e u.symm
  rw [a.positive_iff n]
  simp_rw [h.transition (h.first.source_avoids v) n, h.first.back v]
  exact across_positive h.factor h.far e

public theorem Opposite.intervals (h : Opposite L₀ R₀ L₁ R₁ p q k)
    (h' : Opposite L₀ R₀ L₂ R₂ p₁ q₁ a₀)
    (a : Oriented J L₁ R₁) (a' : Oriented B L₂ R₂) (v₀ : Disjoint J B) :
    q ≤ p₁ ∨ q₁ ≤ p := by
  have d : Disjoint (Ioo p q) (Ioo p₁ q₁) := disjoint_left.mpr fun t u v =>
    disjoint_left.mp v₀ ((h.line a t).mpr u) ((h'.line a' t).mpr v)
  rw [Ioo_disjoint_Ioo, min_le_iff, le_max_iff, le_max_iff] at d
  exact d.imp (fun u => u.resolve_left h.far.not_ge) (fun v => v.resolve_right h'.far.not_ge)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
