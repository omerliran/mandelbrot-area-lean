module

public import MandelbrotArea.ClosedChartBasic

/-!
# Disjoint closed charts give the ordinary hole data
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type}

public theorem charts_to_holes (C : Idx → ℂ → ℂ) (A : Idx → Set ℂ)
    (a : ∀ i, ClosedChart (C i) (A i)) (b : Pairwise (fun i j => Disjoint (A i) (A j))) :
    ∃ D : Holes Idx, D.chart = C ∧ D.hole = A := by
  choose r h using fun i => (a i).extend
  refine ⟨⟨C, r, fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2, ?_⟩,
    rfl, funext fun i => (a i).image⟩
  intro i j ne
  rw [(a i).image, (a j).image]
  exact b ne

end MandelbrotArea.Periods.Renorm.Coverage.Surface
