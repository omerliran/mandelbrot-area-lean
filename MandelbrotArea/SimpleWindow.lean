module

public import MandelbrotArea.SimpleSeparate
public import MandelbrotArea.SolidLevels
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Centered coordinates on a finite intersection of pullbacks
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section

/-- The component through zero of a finite sequence of disk conditions. -/
@[expose] public def window (g : ℂ → ℂ) (D : ℕ → Set ℂ) (N : ℕ) : Set ℂ :=
  connectedComponentIn (⋂ j ∈ Finset.range N, (g^[j]) ⁻¹' D j) 0

/-- A disk chart for the window, centered at any chosen point in it. -/
public theorem window_chart {c : ℂ} {d N : ℕ} {D : ℕ → Set ℂ} {a : ℂ}
    (np : 0 < N) (bd : Bornology.IsBounded (D 0))
    (di : ∀ j < N, ∃ φ, DiskMap φ (D j))
    (v : a ∈ window ((quad c)^[d]) D N) :
    ∃ ψ, DiskMap ψ (window ((quad c)^[d]) D N) ∧ ψ 0 = a := by
  let g := (quad c)^[d]
  let U := ⋂ j ∈ Finset.range N, (g^[j]) ⁻¹' D j
  have e (j : ℕ) : Differentiable ℂ (g^[j]) := by
    rw [show g^[j] = (quad c)^[d*j] from (iterate_mul _ _ _).symm]
    exact Envelope.entire _ _
  have o : IsOpen U := by
    refine isOpen_biInter_finset fun j i ↦ ?_
    obtain ⟨φ,p⟩ := di j (Finset.mem_range.mp i)
    rw [← p.bij.image_eq]
    exact (p.openImage _ isOpen_ball Subset.rfl).preimage (e j).continuous
  have b : Bornology.IsBounded (connectedComponentIn U 0) := by
    refine bd.subset ((connectedComponentIn_subset U 0).trans ?_)
    exact fun _ h ↦ mem_iInter₂.mp h 0 (Finset.mem_range.mpr np)
  refine riemann o.connectedComponentIn isPreconnected_connectedComponentIn b v
    (component_hull ?_)
  intro F s k t z w
  refine mem_iInter₂.mpr fun j i ↦ ?_
  obtain ⟨φ,p⟩ := di j (Finset.mem_range.mp i)
  have r : g^[j] '' F ⊆ D j :=
    image_subset_iff.mpr fun _ h ↦ mem_iInter₂.mp (s h) j i
  exact disk_hull p _ r (k.image (e j).continuous)
    (t.image _ (e j).continuous.continuousOn)
    (Envelope.image (e j) (mapsTo_image _ _) w)

end
end MandelbrotArea.Periods.Renorm.Coverage
