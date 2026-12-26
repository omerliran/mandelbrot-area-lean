module

public import MandelbrotArea.OppositeSpanBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Changing coordinates between two ideal intervals
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {L₀ R₀ L₁ R₁ z : ℂ} {p q k : ℝ}

/-- The change of coordinates is determined by the images of the two
endpoints and the value at the first pole. -/
public theorem change_chart (d : Ends L₀ R₀) (e : Ends L₁ R₁)
    (i : R₀ ≠ R₁) (j : L₁ ≠ R₀)
    (l₁ : target L₀ R₀ L₁ = -(q:ℂ)) (r₁ : target L₀ R₀ R₁ = -(p:ℂ))
    (k₁ : target L₁ R₁ R₀ = -(k:ℂ)) (v₀ : z ≠ R₀) (v₁ : z ≠ R₁) :
    target L₁ R₁ z = across p q k (target L₀ R₀ z) := by
  have den : target L₀ R₀ z - target L₀ R₀ R₁ ≠ 0 := by
    apply sub_ne_zero.mpr
    intro eq
    apply v₁
    simpa only [d.undo v₀, d.undo i.symm] using congrArg (source L₀ R₀) eq
  rw [across, ← sub_neg_eq_add, ← sub_neg_eq_add, ← k₁, ← l₁, ← r₁, ← mul_div_assoc]
  apply (eq_div_iff den).mpr
  simp only [target, sub_sub_sub_cancel_right, flatten]
  field_simp [sub_ne_zero.mpr i, sub_ne_zero.mpr i.symm, sub_ne_zero.mpr j.symm,
    sub_ne_zero.mpr v₀.symm, sub_ne_zero.mpr v₁.symm, sub_ne_zero.mpr e.distinct.symm]
  ring

public theorem Opposite.transition (h : Opposite L₀ R₀ L₁ R₁ p q k) (v₀ : z ≠ R₀) (v₁ : z ≠ R₁) :
    target L₁ R₁ z = across p q k (target L₀ R₀ z) :=
  change_chart h.first h.second h.apart h.off h.left h.right h.reverse v₀ v₁

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
