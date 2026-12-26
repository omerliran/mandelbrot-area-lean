module

public import MandelbrotArea.SingleCutBasic
import MandelbrotArea.SingleCutAway

/-!
# Retracting a detour to one component of a cut graph
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {A : Type*} {R S : A → A → Prop} {f : A → A} {o a b c : A}

/-- A walk around the middle vertex projects to a detour around its image.
When the middle vertex survives the cut, collapse the other components
to the cut vertex before projecting. -/
public theorem SingleCut.detour (h : SingleCut R S f o)
    (i : R a b) (l : R b c) (d : Away R b a c) : Away S (f b) (f a) (f c) := by
  by_cases eq : b = o
  · subst b
    exact d.map f (fun _ ne e => ne (h.unique e)) (fun _ _ edge => .inl (h.send edge))
  let g (y : A) := if Away R o b y then f y else f o
  have base : Away R o b b := .refl eq
  have fix (y : A) (v : Away R o b y) : g y = f y := ite_eq_left v
  have adjacent {y z : A} (v : Away R o b y) (e : R y z) : g z = f z := by
    by_cases k : z = o
    · subst z
      simp [g]
    exact fix z (v.next e k)
  have miss : ∀ ⦃y⦄, y ≠ b → g y ≠ g b := by
    intro y ne
    rw [fix b base]
    by_cases v : Away R o b y
    · rw [fix y v]
      exact fun e => ne (h.inject v e.symm).symm
    rw [show g y = f o from ite_eq_right v]
    exact fun e => eq (h.unique e.symm)
  have edge : ∀ ⦃y z⦄, R y z → S (g y) (g z) ∨ g y = g z := by
    intro y z e
    by_cases v : Away R o b y
    · rw [fix y v,adjacent v e]
      exact .inl (h.send e)
    by_cases w : Away R o b z
    · rw [adjacent w (h.back e),fix z w]
      exact .inl (h.send e)
    exact .inr (by simp [g,v,w])
  have det := d.map g miss edge
  rw [fix b base,adjacent base (h.back i),adjacent base l] at det
  exact det

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
