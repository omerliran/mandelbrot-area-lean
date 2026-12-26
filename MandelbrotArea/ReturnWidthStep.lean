module

public import MandelbrotArea.ReturnWidthBasic
import Mathlib.Topology.Algebra.Field

/-!
# A target period changes the square root by one constant sign
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {Idx Jdx : Type} {S : Layout Idx} {T : Layout Jdx}
  {j : Jdx} {c : ℂ} {g : ℂ → ℂ}

public theorem RootStrip.step (d : RootStrip S T c j g) (w : c ∉ T.region) :
    (∀ z ∈ band 1, g (z+T.width j) = g z) ∨
      (∀ z ∈ band 1, g (z+T.width j) = -g z) := by
  let shift := fun z : ℂ => z + T.width j
  have m : MapsTo shift (band 1) (band 1) := fun _ h => (band_shift _ _ _).mpr h
  have b := d.reg.continuousOn.comp (show ContinuousOn shift (band 1) from
    continuousOn_id.add continuousOn_const) m
  have a : EqOn ((g ∘ shift)^2) (g^2) (band 1) := by
    intro z h
    change g (shift z) ^ 2 = g z ^ 2
    exact add_right_cancel ((d.over _ (m h)).trans
      (((T.turn j).project_step T.cover h).trans (d.over _ h).symm))
  have n : ∀ z ∈ band 1, g z ≠ 0 := by
    intro z h e
    have l := T.strip_in j h
    rw [← d.over z h,e,quad,zero_pow (by decide : 2 ≠ 0),zero_add] at l
    exact w l
  rcases (band_connected zero_lt_one).isPreconnected.eq_or_eq_neg_of_sq_eq b
      d.reg.continuousOn a (fun {_} h => n _ h) with t | t
  · exact Or.inl fun _ h => t h
  · exact Or.inr fun _ h => t h

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
