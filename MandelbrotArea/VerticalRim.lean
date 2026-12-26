module

public import MandelbrotArea.VerticalBasic
import Mathlib.Tactic.FunProp

/-!
# The closed vertical lift and its projection on open times
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {E : Passage S} {s : ℝ}

public theorem Passage.vertical_cont (E : Passage S) (s : ℝ) :
    Continuous (E.verticalLift s) := by
  have c : Continuous (fun t : I ↦ xy (s,(t:ℝ))) := by rw [xy_eq]; fun_prop
  have a : AnalyticOnNhd ℂ E.start.lift fullBand := fun _ h ↦ E.start.lift_reg h
  refine a.continuousOn.comp_continuous c ?_
  intro t
  rw [fullBand,mem_ofPred,xy_im]
  exact t.property

public theorem Passage.vertical_rim (u : s ∈ E.baseInterval) :
    RimLift S id S.proj (E.vertical s u) (E.verticalLift s) := by
  have inside (t : I) (h : t ∈ Ioo (0:I) 1) : xy (s,(t:ℝ)) ∈ band 1 :=
    hline_in (show (t:ℝ) ∈ Ioo (0:ℝ) 1 from h) s
  exact ⟨⟨S.cover.analytic.continuousOn,fun _ _ ↦ rfl⟩, (E.vertical_cont s).continuousOn,
    fun t h ↦ E.start.into (inside t h), fun t h ↦ E.start.cover (inside t h)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
