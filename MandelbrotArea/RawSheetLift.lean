module

public import MandelbrotArea.RawSheetBasic

/-!
# Regularity and open images of lifts away from critical values
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {K U T : Set ℂ} {P G : ℂ → ℂ} {n : ℕ}

public theorem LiftsOn.raw_regular (d : LiftsOn P K (quad x)^[n] G)
    (q : Projection U P) (o : IsOpen U) (m : Disjoint U (rawPost x n))
    (k : IsOpen T) (j : T ⊆ K) :
    AnalyticOnNhd ℂ G T ∧ ∀ z ∈ T, deriv G z ≠ 0 := by
  have a := (iterate_entire x n).mono (subset_univ T)
  refine ⟨(d.mono j).analytic q o k a, fun z h => ?_⟩
  apply (d.mono j).deriv_ne q o k a h
  apply rawBad_regular
  rw [rawBad, mem_preimage, ← d.proj z (j h)]
  exact disjoint_left.mp m (q.into (d.into (j h)))

public theorem LiftsOn.open_image (d : LiftsOn P K (quad x)^[n] G)
    (q : Projection U P) (o : IsOpen U) (m : Disjoint U (rawPost x n))
    (k : IsOpen T) (j : T ⊆ K) : IsOpen (G '' T) := by
  obtain ⟨a,r⟩ := d.raw_regular q o m k j
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,h,rfl⟩
  rw [← (a z h).hasStrictDerivAt.map_nhds_eq (r z h)]
  exact Filter.image_mem_map (k.mem_nhds h)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
