module

public import MandelbrotArea.RimLiftBasic

/-!
# Reversing a rim segment and the low tails of its open lift
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {X : Side S} {G Q : ℂ → ℂ}
  {η : C(I,ℂ)} {v : I → ℂ}

public theorem RimLift.reverse (h : RimLift S Q G η v) :
    RimLift S Q G (backPath η) (v ∘ unitInterval.symm) := by
  have m : MapsTo unitInterval.symm (Ioo 0 1) (Ioo 0 1) := fun _ a => reverse_time a
  exact ⟨h.sheet, h.cont.comp unitInterval.continuous_symm.continuousOn m,
    h.inside.comp m, fun t a => h.along _ (m a)⟩

public theorem LowStart.reverse (h : LowStart X (v ∘ unitInterval.symm)) :
    LowFinish X v := by
  intro r p
  obtain ⟨t,a,b⟩ := h r p
  refine ⟨unitInterval.symm t, ?_, ?_⟩
  · simpa only [unitInterval.symm_zero] using unitInterval.strictAnti_symm a
  intro s i
  have j : unitInterval.symm s ∈ Ioo 0 t :=
    ⟨by simpa only [unitInterval.symm_one] using unitInterval.strictAnti_symm i.2,
     by simpa only [unitInterval.symm_symm] using unitInterval.strictAnti_symm i.1⟩
  simpa only [comp_apply, unitInterval.symm_symm] using b j

public theorem LowFinish.reverse (h : LowFinish X v) :
    LowStart X (v ∘ unitInterval.symm) := by
  intro r p
  obtain ⟨t,a,b⟩ := h r p
  refine ⟨unitInterval.symm t, ?_, ?_⟩
  · simpa only [unitInterval.symm_one] using unitInterval.strictAnti_symm a
  intro s i
  exact b (show unitInterval.symm s ∈ Ioo t 1 from
    ⟨by simpa only [unitInterval.symm_symm] using unitInterval.strictAnti_symm i.2,
     by simpa only [unitInterval.symm_zero] using unitInterval.strictAnti_symm i.1⟩)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
