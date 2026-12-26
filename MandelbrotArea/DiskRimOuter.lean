module

public import MandelbrotArea.DiskRimBasic

/-!
# Images of the disks omitted at a stage
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a z : ℂ} {P : ℂ ≃ₜ ℂ} {m h j k : ℕ} {ψ φ : ℂ → ℂ} {s : ℝ}
  {G : ℕ → ℂ → ℂ} {D : ℂ → Set ℂ} {T : ℂ → ℂ} {B : Layout (Fin (m+1))}

public theorem Layered.kept_iff (l : Layered m x P ψ φ s G k h D)
    (c : Cycles m x P) (p : j ≤ h) (v : a ∈ markSet m x P h) (f : z ∈ D a) :
    z ∈ keptDisks m x P j D ↔ a ∈ markSet m x P j := by
  constructor
  · intro u
    obtain ⟨b,t,w⟩ := mem_iUnion₂.mp u
    rw [l.layer.unique v (markSet_mono c p t) f w]
    exact t
  · exact fun t ↦ mem_iUnion₂.mpr ⟨a,t,f⟩

public theorem Layered.off_mapsTo (l : Layered m x P ψ φ s G k h D)
    (c : Cycles m x P) (p : j ≤ h) (v : a ∈ markSet m x P h) (t : a ∉ markSet m x P j)
    (e : T = quad x ∨ T = P ∘ quad x) (g : AtStage B x ψ φ s G k (h-j)) :
    MapsTo (T^[j]) (D a) B.region := by
  intro z f
  change z ∈ T^[j] ⁻¹' B.region
  rw [l.stage_exterior e p g]
  exact (l.kept_iff c p v f).not.mpr t

end MandelbrotArea.Periods.Renorm.Coverage.Surface
