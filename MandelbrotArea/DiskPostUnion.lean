module

public import MandelbrotArea.DiskPostBasic

/-!
# The retained disks at each earlier depth
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m h j k : ℕ} {ψ φ : ℂ → ℂ} {s : ℝ}
  {G : ℕ → ℂ → ℂ} {D : ℂ → Set ℂ} {T : ℂ → ℂ}

public theorem Layered.union_eq (l : Layered m x P ψ φ s G k h D)
    (e : T = quad x ∨ T = P ∘ quad x) (p : j ≤ h) :
    T^[j] ⁻¹' holes m x ψ φ s G k (h-j) = ⋃ b ∈ markSet m x P j, D b := by
  ext z
  rw [mem_preimage, holes, mem_iUnion₂, mem_iUnion₂]
  constructor
  · rintro ⟨i, r, t⟩
    obtain ⟨a, b, v⟩ := (l.cut T e j p i r z).mp t
    exact ⟨a, ⟨i, r, b.symm⟩, v⟩
  · rintro ⟨a, ⟨i, r, b⟩, v⟩
    exact ⟨i, r, l.mapsTo_hole e p r b.symm v⟩

public theorem Layered.restrict (l : Layered m x P ψ φ s G k h D)
    (c : Cycles m x P) (p : j ≤ h) :
    DiskLayer (markSet m x P j) D := by
  have sub := markSet_mono c p
  exact ⟨fun a t => l.layer.pointed a (sub t),
    fun a t b v => l.layer.apart a (sub t) b (sub v)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
