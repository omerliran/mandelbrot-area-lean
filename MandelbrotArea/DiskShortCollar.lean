module

public import MandelbrotArea.DiskShortBasic

/-!
# An open collar separating one physical disk from the other disks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a : ℂ} {M : Set ℂ} {D : ℂ → Set ℂ}

public theorem DiskLayer.collar (d : DiskLayer M D) (e : M.Finite) (v : a ∈ M) :
    ∃ (U : Set ℂ) (C : ℂ → ℂ), DiskCollar M D a U C := by
  let others := ⋃ b ∈ M \ {a}, D b
  have closed : IsClosed others :=
    (e.subset (sdiff_subset : M \ {a} ⊆ M)).isClosed_biUnion
      fun b t => (d.pointed b t.1).compact.isClosed
  have away : D a ⊆ othersᶜ := by
    intro z hz w
    obtain ⟨b, t, k⟩ := mem_iUnion₂.mp w
    exact t.2 (d.unique t.1 v k hz)
  obtain ⟨C, chart, center⟩ := d.pointed a v
  obtain ⟨r, large, reg, inj, into⟩ := chart.grow closed.isOpen_compl away
  have pos := zero_lt_one.trans large
  obtain ⟨ψ, disk, origin⟩ := round_chart (c := 0) pos (by simpa using pos)
  have map : DiskMap (C ∘ ψ) (C '' ball 0 r) :=
    DiskMap.of_bij (reg.comp disk.analytic disk.bij.mapsTo) (inj.bijOn_image.comp disk.bij)
  have apart : ∀ b ∈ M, b ≠ a → Disjoint (C '' ball 0 r) (D b) := by
    intro b hb ne
    exact disjoint_left.mpr fun _ u w =>
      into.image_subset u (mem_iUnion₂.mpr ⟨b, ⟨hb, ne⟩, w⟩)
  refine ⟨_, _, ⟨map, by rw [comp_apply, origin, center], ?_⟩, ?_, apart⟩
  · intro z hz
    refine ⟨fun t => ?_, fun eq => eq.symm ▸ v⟩
    by_contra ne
    exact disjoint_left.mp (apart z t ne) hz (interior_subset (d.pointed z t).interior)
  rw [← chart.image]
  exact image_mono (closedBall_subset_ball large)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
