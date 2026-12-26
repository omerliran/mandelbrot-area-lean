module

public import MandelbrotArea.MoveHitBasic

/-!
# Transport of a lifted lane and its starting island by a deck transformation
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G Q : ℂ → ℂ} {U Y : Set ℂ} {x : ℂ} {n : ℕ} {i : Idx}

public theorem LiftedLane.move (l : LiftedLane E B x n U P G F J i Y)
    (d : Deck P Q) (g : Q '' Y ∈ B.lifted P) :
    LiftedLane E B x n U P (Q ∘ G) (F ∘ invFunOn Q disk) J i (Q '' Y) := by
  have sub := Layout.lifted_sub l.start.lifted
  refine ⟨l.layout, l.apart, l.recovers.move d, l.good, l.sub,
    g, l.start.maps, ?_, ?_, ?_⟩
  · rintro _ ⟨z, k, rfl⟩
    rw [comp_apply, d.map.bij.invOn_invFunOn.1 (sub k)]
    exact l.start.back k
  · exact fun _ j => mem_image_of_mem Q (l.start.feet j)
  · intro s j
    change P (Q (E.foot G s)) ∉ interior (B.island i)
    rw [d.over _ (sub (l.start.feet j))]
    exact l.start.rim s j

end MandelbrotArea.Periods.Renorm.Coverage.Surface
