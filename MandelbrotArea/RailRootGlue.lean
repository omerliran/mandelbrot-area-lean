module

public import MandelbrotArea.RailRootBasic

/-!
# Gluing compatible square roots on closed pieces of a trace
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a : ℂ} {A B : Set ℂ} {f g : ℂ → ℂ}

public theorem BranchOn.glue (d : BranchOn a A f) (e : BranchOn a B g)
    (h : IsClosed A) (i : IsClosed B) (m : EqOn f g (A ∩ B)) :
    ∃ F : ℂ → ℂ, BranchOn a (A ∪ B) F ∧ EqOn F f A ∧ EqOn F g B := by
  let F (z : ℂ) := if z ∈ A then f z else g z
  have left : EqOn F f A := fun _ hz => ite_eq_left hz
  have right : EqOn F g B := by
    intro z hz
    by_cases v : z ∈ A
    · exact (left v).trans (m ⟨v,hz⟩)
    exact ite_eq_right v
  refine ⟨F,⟨(d.cont.congr left).union_of_isClosed (e.cont.congr right) h i,?_⟩,left,right⟩
  rintro z (v | v)
  · rw [left v, d.sq z v]
  rw [right v, e.sq z v]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
