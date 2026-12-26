module

public import MandelbrotArea.HoleLayoutBasic

/-!
# Open chart images and an open set missed by the exterior
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {r : ℝ}

public theorem Holes.enlarged_open (D : Holes Idx) (i : Idx) (s : r ≤ D.radius i) :
    IsOpen (D.enlarged i r) := by
  have b : ball (0:ℂ) r ⊆ ball 0 (D.radius i) := ball_subset_ball s
  exact chart_open isOpen_ball ((D.analytic i).mono b) ((D.inj i).mono b)

public theorem Holes.missing (D : Holes Idx) (i : Idx) : (interior D.exteriorᶜ).Nonempty := by
  have b : D.enlarged i 1 ⊆ D.hole i := image_mono ball_subset_closedBall
  have s : D.enlarged i 1 ⊆ D.exteriorᶜ := by
    rw [Holes.exterior,compl_compl]
    exact b.trans (subset_iUnion D.hole i)
  exact ⟨D.chart i 0,interior_maximal s (D.enlarged_open i (D.extra i).le)
    ⟨0,mem_ball_self zero_lt_one,rfl⟩⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
