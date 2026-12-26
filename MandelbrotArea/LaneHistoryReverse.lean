module

public import MandelbrotArea.LaneHistoryBasic

/-!
# Enlarging the allowed family and reversing a lifted join
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {γ : C(I,ℂ)} {X Y : Set C(I,ℂ)}

public theorem LiftJoin.mono (h : LiftJoin m x P X γ) (i : X ⊆ Y) :
    LiftJoin m x P Y γ := by
  obtain ⟨η,t,v⟩ := h
  refine ⟨η,t,?_⟩
  clear t
  induction v with
  | single w => exact .single (i w)
  | join _ _ q a l r => exact .join l r q a

public theorem LiftJoin.reverse (h : LiftJoin m x P X γ)
    (r : ∀ ξ ∈ X, backPath ξ ∈ X) : LiftJoin m x P X (backPath γ) := by
  obtain ⟨η,t,v⟩ := h
  refine ⟨backPath η,backPath_same t,Sewn.reverse v ?_⟩
  intro ξ w
  exact r (projectPath x P ξ) w

end MandelbrotArea.Periods.Renorm.Coverage.Surface
