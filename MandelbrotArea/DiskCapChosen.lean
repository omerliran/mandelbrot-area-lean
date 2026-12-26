module

public import MandelbrotArea.DiskCapBasic

/-!
# Centered charts and unmarked rim points
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a z : ℂ} {D : ℂ → Set ℂ} {M : Set ℂ}

public theorem DiskLayer.frames (d : DiskLayer M D) : ∃ χ, DiskFrames M D χ := by
  have h := d.pointed
  unfold PointedChart at h
  choose! χ charts centers using h
  exact ⟨χ, d, charts, centers⟩

public theorem DiskLayer.rim_unmarked (d : DiskLayer M D)
    (u : a ∈ M) (v : z ∈ frontier (D a)) : z ∉ M := by
  intro t
  have h := d.pointed a u
  have k : z ∈ D a ∩ M := ⟨h.compact.isClosed.frontier_subset v, t⟩
  rw [d.isolated u, mem_singleton_iff] at k
  exact v.2 (k.symm ▸ h.interior)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
