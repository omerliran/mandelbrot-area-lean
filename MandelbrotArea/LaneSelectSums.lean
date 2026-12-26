module

public import MandelbrotArea.LaneSelectBasic
import Mathlib.Tactic.Choose

/-!
# A common density over the marked points at all labels
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {q : ℕ}

public theorem StripCost.by_label [Fintype Idx] {D : Idx → Finset ℂ} {r : Idx → ℝ}
    {p : Idx → ℂ → (ℂ → ℝ) → Prop} (b : ∀ i, (D i).card ≤ q) (a : ∀ i, 0 ≤ r i)
    (h : ∀ i z, z ∈ D i → ∃ V, StripCost V (r i) ∧ p i z V)
    (v : ∀ i z V W, p i z V → V ≤ W → p i z W) :
    ∃ V, StripCost V ((q:ℝ) * ∑ i, r i) ∧ ∀ i z, z ∈ D i → p i z V := by
  have each (i : Idx) : ∃ V, StripCost V ((q:ℝ) * r i) ∧ ∀ z ∈ D i, p i z V := by
    choose U c t using fun z : ↥(D i) => h i z.val z.property
    obtain ⟨cost, major⟩ := StripCost.sum (r := fun _ => r i) c
    refine ⟨_, cost.mono ?_, fun z m => v i z _ _ (t ⟨z,m⟩) (major ⟨z,m⟩)⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (b i)) (a i)
  choose U c t using each
  obtain ⟨cost, major⟩ := StripCost.sum (r := fun i => (q:ℝ) * r i) c
  rw [← Finset.mul_sum] at cost
  exact ⟨_, cost, fun i z m => v i z _ _ (t i z m) (major i)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
