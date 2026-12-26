module

public import MandelbrotArea.IslandHullBasic

/-!
# Away from the exterior, only the given island is present locally
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {z : ℂ}

public theorem Layout.only_near {Idx : Type} [Finite Idx] (S : Layout Idx)
    (r : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    {i : Idx} (p : z ∈ S.island i) :
    ∀ᶠ w in 𝓝 z, w ∉ S.region → w ∈ S.island i := by
  have others : ∀ᶠ w in 𝓝 z, ∀ j ∈ ({i}ᶜ : Set Idx), w ∉ S.island j := by
    apply (eventually_all_finite (Set.toFinite _)).mpr
    intro j hj
    exact (S.closedChart j).compact.isClosed.isOpen_compl.mem_nhds
      (disjoint_right.mp (r (show j ≠ i from hj)) p)
  filter_upwards [others] with w hw
  intro outside
  by_contra n
  apply outside
  exact (S.outside w).mpr fun j => if h : j = i then h.symm ▸ n else hw j h

end MandelbrotArea.Periods.Renorm.Coverage.Surface
