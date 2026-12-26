module

public import MandelbrotArea.SewTrimBasic

/-!
# Clearance across a gap, a forgotten connector and an active span
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b y : ℂ} {K M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β α₁ β₁ : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {η : C(I,ℂ)}

public theorem ActiveSpan.join_clear (g : DiskGap M D L α α₁ a y)
    (u : Connector f p cL α₁ β₁ y) (k : M.Finite) (i : K ⊆ M)
    (na : y ∉ K) (d : ActiveSpan f p cL i β₁ β y b η) :
    ∀ s ∈ Ioo α β, ∀ z ∈ K, L s ∉ D z := by
  intro s hs z hz
  rcases lt_or_ge s α₁ with left | left
  · exact g.clear s ⟨hs.1, left⟩ z (i hz)
  rcases le_or_gt s β₁ with right | right
  · exact u.clear k i na s ⟨left, right⟩ z hz
  exact d.clear s ⟨right, hs.2⟩ z hz

end MandelbrotArea.Periods.Renorm.Coverage.Surface
