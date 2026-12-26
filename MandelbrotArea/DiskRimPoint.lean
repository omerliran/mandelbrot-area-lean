module

public import MandelbrotArea.DiskRimBasic

/-!
# A retained disk's rim misses the interior of the retained union
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a z : ℂ} {P : ℂ ≃ₜ ℂ} {m n h j k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ}
  {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {D : ℂ → Set ℂ}

public theorem Layered.rim_off (l : Layered m x P ψ φ s G k h D)
    (d : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (p : j ≤ h) (v : a ∈ markSet m x P j) (u : z ∈ frontier (D a)) :
    z ∈ D a ∧ z ∉ interior (keptDisks m x P j D) := by
  have layer := l.restrict d.cycle p
  have f : (markSet m x P j).Finite := (d.cycle.count d.pos j).1
  have k := (layer.pointed a v).compact.isClosed.frontier_subset u
  exact ⟨k, fun t => u.2 ((layer.interior_union f v k).mp t)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
