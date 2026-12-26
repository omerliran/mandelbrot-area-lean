module

public import MandelbrotArea.SingleTestBasic
import Mathlib.Tactic.Ring

/-!
# Reversing a lifted segment and its affine leaf time
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {X Y : Side S} {G Q : ℂ → ℂ}
  {η : C(I,ℂ)} {v : I → ℂ} {L : ℝ → ℂ} {a b : ℝ}

public theorem RimLift.reversed (h : RimLift S Q G η v) (l : LowStart X v) (u : LowFinish Y v)
    (p : ∀ t : I, η t = L (leafTime a b t)) :
    RimLift S Q G (backPath η) (v ∘ unitInterval.symm) ∧
    LowStart Y (v ∘ unitInterval.symm) ∧ LowFinish X (v ∘ unitInterval.symm) ∧
    ∀ t : I, backPath η t = L (leafTime b a t) := by
  refine ⟨h.reverse, u.reverse, LowStart.reverse ?_, fun t => ?_⟩
  · have e : (v ∘ unitInterval.symm) ∘ unitInterval.symm = v :=
      funext fun t => congrArg v (unitInterval.symm_symm t)
    rwa [e]
  · refine (p (unitInterval.symm t)).trans (congrArg L ?_)
    change a + (b - a) * (1 - t.val) = b + (a - b) * t.val
    ring

end MandelbrotArea.Periods.Renorm.Coverage.Surface
