module

public import MandelbrotArea.DiskGapBasic

/-!
# Projecting a gap and retaining its two endpoint marks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a b : ℂ} {P : ℂ ≃ₜ ℂ} {K M : Set ℂ} {m h j k : ℕ} {ψ φ : ℂ → ℂ}
  {s : ℝ} {G : ℕ → ℂ → ℂ} {D : ℂ → Set ℂ} {T : ℂ → ℂ} {B : Layout (Fin (m+1))}
  {L : ℝ → ℂ} {α β : ℝ}

public theorem DiskGap.exterior (g : DiskGap (markSet m x P j) D L α β a b)
    (c : ContinuousOn L (Icc 0 1)) (l : Layered m x P ψ φ s G k h D)
    (p : j ≤ h) (e : T = quad x ∨ T = P ∘ quad x)
    (r : AtStage B x ψ φ s G k (h-j)) :
    MapsTo (T^[j] ∘ g.arc c) (Ioo 0 1) B.region := by
  intro t w
  change g.arc c t ∈ T^[j] ⁻¹' B.region
  rw [l.stage_exterior e p r]
  intro hit
  obtain ⟨z,u,v⟩ := mem_iUnion₂.mp hit
  exact g.away c w u v

public theorem DiskGap.shrink (g : DiskGap M D L α β a b)
    (r : K ⊆ M) (u : a ∈ K) (v : b ∈ K) : DiskGap K D L α β a b :=
  ⟨⟨g.left.time,u,g.left.point⟩, ⟨g.right.time,v,g.right.point⟩, g.lt,
    fun t w z k ↦ g.clear t w z (r k)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
