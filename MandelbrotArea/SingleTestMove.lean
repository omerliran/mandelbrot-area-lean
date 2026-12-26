module

public import MandelbrotArea.SingleTestBasic

/-!
# Aligning an open path lift with a fixed physical sheet
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {X Y X' Y' : Side S}
  {G Q R g : ℂ → ℂ} {v : I → ℂ} {η : C(I,ℂ)}

private theorem move_low_band (X : Side S) (d : ClosedDeck S.proj g) (r : ℝ) :
    MapsTo g (X.lowBand r) ((X.move d).lowBand r) :=
  fun _ m => ⟨d.map.bij.mapsTo m.1,(X.move_height d m.1).trans_lt m.2⟩

public theorem LowStart.move (h : LowStart X v) (d : ClosedDeck S.proj g) :
    LowStart (X.move d) (g ∘ v) := by
  intro r p
  obtain ⟨t,a,b⟩ := h r p
  exact ⟨t,a,(move_low_band X d r).comp b⟩

public theorem LowFinish.move (h : LowFinish Y v) (d : ClosedDeck S.proj g) :
    LowFinish (Y.move d) (g ∘ v) := by
  intro r p
  obtain ⟨t,a,b⟩ := h r p
  exact ⟨t,a,(move_low_band Y d r).comp b⟩

public theorem RimLift.align (h : RimLift S Q R η v) (a : PhysicalSheet S Q G)
    (m : SheetMatch G R X Y X' Y') (l : LowStart X' v) (u : LowFinish Y' v) :
    ∃ w : I → ℂ, RimLift S Q G η w ∧ LowStart X w ∧ LowFinish Y w := by
  obtain ⟨g,d,rfl,rfl,e⟩ := m
  refine ⟨g ∘ v,⟨a,d.map.analytic.continuousOn.comp h.cont h.inside,
    d.map.bij.mapsTo.comp h.inside,?_⟩,l.move d,u.move d⟩
  exact fun t p => (h.along t p).trans (e (h.inside p)).symm

end MandelbrotArea.Periods.Renorm.Coverage.Surface
