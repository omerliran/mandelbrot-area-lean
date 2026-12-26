module

public import MandelbrotArea.SewStageBasic

/-!
# Projecting a significant gap through the next stage
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a b : ℂ} {P : ℂ ≃ₜ ℂ} {m j : ℕ} {N : Set ℂ}
  {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ} {L : ℝ → ℂ} {α β : ℝ}
  {f : DiskFrames N D χ} {cL : ContinuousOn L (Icc 0 1)}

/-- Record the finer word on the gap itself, then project its nonempty
block through the marks that disappear in one step. -/
public theorem DiskGap.sewn
    {p₁ : markSet m x P (j+1) ⊆ N} {X : Set C(I,ℂ)}
    (g : DiskGap (markSet m x P j) D L α β a b)
    (i : markSet m x P j ⊆ markSet m x P (j+1))
    (k : (markSet m x P (j+1)).Finite)
    (e : g.essential cL f (i.trans p₁))
    (occ : ∀ s t y z, ∀ h : DiskGap (markSet m x P (j+1)) D L s t y z,
      h.essential cL f p₁ →
      (projectPath x P)^[j+1] (h.path cL f p₁) ∈ X) :
    ∃ η, Same (labels m x)
      ((projectPath x P)^[j] (g.path cL f (i.trans p₁))) η ∧
      Sewn (extra m x P 1) ((projectPath x P) ⁻¹' X) η := by
  obtain ⟨ω, v⟩ := record_word f p₁ k cL (g.left.promote i) (g.right.promote i) g.lt.le
  obtain ⟨γ, block, same⟩ := g.block i k v e
  refine ⟨(projectPath x P)^[j] γ, push_same same, block.project ?_⟩
  intro ξ hx
  obtain ⟨s, t, _, _, y, z, h, active, rfl⟩ := v.occurrence hx
  exact occ s t y z h active

end MandelbrotArea.Periods.Renorm.Coverage.Surface
