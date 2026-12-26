module

public import MandelbrotArea.StationaryTypes
public import MandelbrotArea.StationaryNormalized
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Translation symmetry of the limiting differential

Each limiting mark comes from a sequence of orbit labels. When their
limiting action is translation, its derivative tends to one. The
normalized pullback then gives the same value at the translated point.
-/

open Set Filter
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {q : ℂ → ℂ}
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    (tr : Translations A U)

include mu an t tr

/-- Translating by any limiting mark preserves the differential wherever
both its initial and translated values are off the marks. -/
public theorem symmetric {a : ℂ} (m : a ∈ E A U) {x : ℂ}
    (hx : x ∈ (E A U)ᶜ) (hy : a+x ∈ (E A U)ᶜ) : q (a+x) = q x := by
  obtain ⟨k, b, path⟩ := orbit mu m
  obtain ⟨go, slope⟩ := path.travel mu (tendsto_const_nhds (x := x))
  rw [tr path, one_mul] at go
  rw [tr path] at slope
  have moved : Tendsto (fun i ↦ (A i).G (k i) x) (U : Filter ι) (𝓝[(E A U)ᶜ] (a+x)) := by
    rw [nhdsWithin_eq_nhds.mpr ((E_closed A U).isOpen_compl.mem_nhds hy)]
    exact go
  have values := t.tendsto_comp (an.continuousOn _ hy) hy moved
  have shifted := (slope.pow 2).mul values
  rw [one_pow, one_mul] at shifted
  have base := (normalized_limit mu an t (path.lt.mono fun _ h ↦ h.le)).tendsto_at hx
  exact tendsto_nhds_unique_of_eventuallyEq shifted base
    (Eventually.of_forall fun i ↦ ((A i).prefix_pull (k i) x).symm)

/-- In the integer case the differential has period one off its marks. -/
public theorem symmetric_one (marks : E A U = range (fun m : ℤ ↦ (m:ℂ))) :
    ∀ x ∈ (E A U)ᶜ, q (x+1) = q x := by
  intro x hx
  rw [add_comm]
  refine symmetric mu an t tr (one_mem_E A U) hx ?_
  intro bad
  rw [marks] at bad
  obtain ⟨m, hm⟩ := bad
  apply hx
  rw [marks]
  change (m:ℂ) = 1+x at hm
  exact ⟨m-1, by simp only [Int.cast_sub, Int.cast_one, hm, add_sub_cancel_left]⟩

end MandelbrotArea.Periods.Stationary.Focus
