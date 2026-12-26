module

public import MandelbrotArea.StripArcBasic

/-!
# Normalizing the terminal side of a rim lift
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {i : Idx} {X : Side S}
  {Q G : ℂ → ℂ} {η : C(I,ℂ)} {v : I → ℂ}

public theorem RimLift.to_side (h : RimLift S Q G η v)
    (e : X.atLabel i) (u : LowFinish X v) :
    ∃ g : ℂ → ℂ, ∃ d : ClosedDeck S.proj g, X.move d = S.side i ∧
    ∃ H : ℂ → ℂ, RimLift S Q H η (g ∘ v) ∧ LowFinish (S.side i) (g ∘ v) := by
  obtain ⟨g, d, arc⟩ := e
  have side : X.move d = S.side i := Side.arc_ext arc
  obtain ⟨f, back, inv⟩ := d.inverse
  refine ⟨g, d, side, G ∘ f, ⟨h.sheet.predeck back, d.map.analytic.continuousOn.comp h.cont h.inside,
    d.map.bij.mapsTo.comp h.inside, ?_⟩, side ▸ u.move d⟩
  intro t p
  exact (h.along t p).trans (congrArg G (inv.1 (ball_subset_closedBall (h.inside p)))).symm

end MandelbrotArea.Periods.Renorm.Coverage.Surface
