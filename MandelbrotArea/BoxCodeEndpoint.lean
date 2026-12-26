module

public import MandelbrotArea.BoxCodeBasic

/-!
# A bounded set of primary endpoint pairs for the physical lanes
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m n h k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ}
  {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {S : Layout (Fin (m+1))}

public theorem fixed_pairs [Fintype (Lane S)]
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (w : Layered m x P ψ φ s G k h D)
    (y : AtStage S x ψ φ s G k h)
    (c : ∀ i, S.chart i 0 = (quad x)^[i.val] 0)
    (d : DiskFrames (markSet m x P h) D χ) :
    ∃ R : Finset (ℂ × ℂ), (R.card : ℝ) ≤ 16/5 * (m+1 : ℕ) ∧
      (∀ v ∈ R, v.1 ∈ labels m x ∧ v.2 ∈ labels m x) ∧
      ∀ l : Lane S, ∃ v ∈ R, FixedPair D m x P l.rep v := by
  have pairs (l : Lane S) : ∃ v, FixedPair D m x P l.rep v := by
    obtain ⟨a, ha, b, hb, g⟩ := l.rep.primary_leaves z w y c d
    exact ⟨(a, b), ha, hb, fun r hr => (g r hr).2⟩
  choose f hf using pairs
  refine ⟨Finset.univ.image f, ?_, ?_, fun l =>
    ⟨f l, Finset.mem_image_of_mem f (Finset.mem_univ l), hf l⟩⟩
  · have upper := Lane.card S
    rw [Fintype.card_fin] at upper
    apply le_trans _ upper
    rw [Nat.cast_le, ← Finset.card_univ]
    exact Finset.card_image_le
  · intro v hv
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨(hf l).1, (hf l).2.1⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
