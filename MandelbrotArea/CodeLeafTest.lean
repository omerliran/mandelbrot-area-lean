module

public import MandelbrotArea.CodeLeafBasic

/-!
# Transferring a physical interval test between leaves with the same code
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a b b' x₁ x₂ : ℂ} {P : ℂ ≃ₜ ℂ} {m n h j k : ℕ} {ψ φ : ℂ → ℂ}
  {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L L' : ℝ → ℂ} {α β : ℝ} {cL : ContinuousOn L (Icc 0 1)} {ω : List C(I,ℂ)}
  {d : DiskFrames (markSet m x P h) D χ} {S : Layout (Fin (m+1))}
  {p₀ : markSet m x P j ⊆ markSet m x P h} {V₀ : ℂ → ℝ}

public theorem CodeLeaf.transfer
    (v : CodeLeaf d a b ω L) (v' : CodeLeaf d a b' ω L')
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (u : j ≤ h) (w : Layered m x P ψ φ s G k h D)
    (y : AtStage S x ψ φ s G k (h-j)) (e : S.marks = labels m x)
    (g : DiskGap (markSet m x P j) D L α β x₁ x₂)
    (q : g.essential cL d p₀)
    (t : RunTest S x P j (g.path cL d p₀) V₀) :
    ∃ s t, DiskGap (markSet m x P j) D L' s t x₁ x₂ ∧ Tested V₀ L' (Ioo s t) := by
  obtain ⟨_, _, source, first⟩ := v
  obtain ⟨_, _, target, second⟩ := v'
  obtain ⟨s₁, s₂, gap, run, same⟩ :=
    source.transfer_test target (first.compare second) z u w y e g q
  exact ⟨s₁, s₂, gap, t _ _ _ run same⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
