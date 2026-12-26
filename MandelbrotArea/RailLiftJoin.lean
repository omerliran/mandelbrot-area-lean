module

public import MandelbrotArea.RailLiftBasic

/-!
# Terminal points of a lifted connector lie in one path component
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {B W K : Set ℂ} {P G g : ℂ → ℂ} {x y : ℂ}

public theorem LiftsOn.terminals (d : LiftsOn P K g G)
    (b : B ⊆ K) (m : MapsTo g B W) (k : IsPathConnected B)
    (i : x ∈ B) (j : y ∈ B) :
    JoinedIn (overIsland P W) (G x) (G y) ∧
      islandAt P W (G x) = islandAt P W (G y) := by
  have inside : MapsTo G B (overIsland P W) := by
    intro z h
    refine ⟨d.into (b h), ?_⟩
    rw [mem_preimage, d.proj z (b h)]
    exact m h
  have joined := ((k.joinedIn x i y j).map (d.cont.mono b)).mono inside.image_subset
  exact ⟨joined, pathComponentIn_congr joined.symm⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
