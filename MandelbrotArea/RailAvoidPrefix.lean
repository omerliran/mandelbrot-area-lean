module

public import MandelbrotArea.RailAvoidBasic

/-!
# The closed first-arrival prefix as a rail
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℂ} {M N U V : Set ℂ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {L : ℝ → ℂ} {cL : ContinuousOn L (Icc 0 1)} {α β : ℝ} {ω : List C(I,ℂ)}

public theorem Arrival.reached_sub (u : Arrival f p cL α a β b ω) (k : M.Finite) :
    (↑(reachedMarks ω b) : Set ℂ) ⊆ M := by
  intro z h
  obtain ⟨_,_,d⟩ := (u.visited k).mpr h
  exact d.mark

public theorem Arrival.rail (u : Arrival f p cL α a β b ω)
    (i : InjOn L (Icc α β)) (j : L α ∈ U) (r : L β ∈ V) (s : V ⊆ D b)
    (t : ∀ x ∈ Ioc α β, L x ∉ U) : Rail U V u.path := by
  have inj : Injective (leafTime α β) := by
    intro x y e
    unfold leafTime at e
    exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr u.lt.ne') (add_left_cancel e))
  have bound := leafTime_closed u.lt.le
  constructor
  · exact fun x y e => inj (i (bound x) (bound y) e)
  · change L (leafTime α β 0) ∈ U
    rwa [leafTime_zero]
  · change L (leafTime α β 1) ∈ V
    rwa [leafTime_one]
  · intro x h
    apply inj
    rw [leafTime_zero]
    exact le_antisymm (le_of_not_gt fun q => t _ ⟨q,(bound x).2⟩ h) (bound x).1
  · intro x h
    apply inj
    rw [leafTime_one]
    exact le_antisymm (bound x).2 (le_of_not_gt fun q => u.miss ⟨(bound x).1,q⟩ (s h))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
