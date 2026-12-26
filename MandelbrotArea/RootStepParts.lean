module

public import MandelbrotArea.RootStepBasic
import MandelbrotArea.TipCutTimes
import Mathlib.Tactic.FunProp

/-!
# Restricting square root transport to the two caps and the middle
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U V : Set ℂ} {a x y p q : ℂ} {γ η ρ : C(I,ℂ)}

public theorem RootStep.parts (d : CapJoin M U V p q γ η ρ)
    (h : RootStep a d.path x y) :
    ∃ w v, RootStep a γ x w ∧ RootStep a η w v ∧ RootStep a ρ y v := by
  obtain ⟨ξ,rfl,rfl,sq⟩ := h
  have part (u : I → I) (c : Continuous u) (τ : C(I,ℂ))
      (e : ∀ t, d.path (u t) = τ t) : RootStep a τ (ξ (u 0)) (ξ (u 1)) :=
    ⟨⟨_,ξ.continuous.comp c⟩,rfl,rfl,fun t => by rw [← e t]; exact sq (u t)⟩
  refine ⟨ξ (leftCut 1),ξ (rightCut 1),?_,?_,?_⟩
  · have l : leftCut 0 = 0 := Subtype.ext (by simp [leftCut])
    simpa only [l] using part leftCut (by unfold leftCut; fun_prop) γ d.left_time
  · have c : Continuous (tipTime 1) := by
      unfold tipTime
      exact Continuous.subtype_mk
        (continuous_const.lineMap continuous_const continuous_subtype_val) _
    simpa only [tipTime_zero,tipTime_one] using part (tipTime 1) c η d.tipTime
  · have r : rightCut 0 = 1 := Subtype.ext (by simp [rightCut])
    simpa only [r] using part rightCut (by unfold rightCut; fun_prop) ρ d.right_time

end MandelbrotArea.Periods.Renorm.Coverage.Surface
