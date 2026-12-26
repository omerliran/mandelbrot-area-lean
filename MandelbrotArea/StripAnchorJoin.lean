module

public import MandelbrotArea.StripAnchorBasic

/-!
# Joining lifted points of the low strip over its enlarged chart
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {i : Idx} {V : Set ℂ} {P Γ : ℂ → ℂ}
  {R r δ : ℝ} {x y : ℂ}

public theorem StripRoom.join (d : StripRoom S i V R r δ) (p : 0 < R)
    (h : Anchors S P i R Γ) (u : x ∈ band δ) (v : y ∈ band δ) :
    JoinedIn (overIsland P (S.chart i '' ball 0 r)) (Γ x) (Γ y) := by
  have sub : band δ ⊆ band 1 := fun _ hz => ⟨hz.1, hz.2.trans_le d.narrow⟩
  have lift := LiftsOn.mono h sub
  have conn := (band_convex δ).isPathConnected ⟨x, u⟩
  refine ((conn.joinedIn x u y v).map lift.cont).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨lift.into hz, ?_⟩
  have room := d.low hz
  have bound : ‖S.strip i z‖ < R := mem_ball_zero_iff.mp (d.grown.into.image_subset room)
  change P (Γ z) ∈ S.chart i '' ball 0 r
  rw [lift.proj z hz, comp_apply, radialCut_fix p bound.le]
  exact room

end MandelbrotArea.Periods.Renorm.Coverage.Surface
