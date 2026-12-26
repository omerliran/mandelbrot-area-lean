module

public import MandelbrotArea.SingleCutBasic
import MandelbrotArea.SingleCutAway

/-!
# Reflecting edges in one component with its cut vertex

A lifted edge starting in a component stays there or ends at the cut
vertex. In either case its other endpoint is determined by its image.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {A : Type*} {R S : A → A → Prop} {f : A → A} {o a c : A}

public theorem SingleCut.distinct (h : SingleCut R S f o)
    (i : a ≠ o → c ≠ o → Away R o a c) (q : a ≠ c) : f a ≠ f c := by
  intro e
  have u : a ≠ o := fun t => q (t.trans (h.unique (e.symm.trans (congrArg f t))).symm)
  have v : c ≠ o := fun t => u (h.unique (e.trans (congrArg f t)))
  exact q (h.inject (i u v) e)

private theorem SingleCut.reflect_from (h : SingleCut R S f o)
    (i : c ≠ o → Away R o c a) (p : S (f a) (f c)) : R a c := by
  obtain ⟨z,l,e⟩ := h.lift p
  have t : c = z := by
    by_contra d
    exact h.distinct (fun u v => (i u).next l v) d e.symm
  exact t.symm ▸ l

public theorem SingleCut.reflect (h : SingleCut R S f o) (r : ∀ ⦃a c⦄, S a c → S c a)
    (i : a ≠ o → c ≠ o → Away R o a c) (q : a ≠ c) (p : S (f a) (f c)) : R a c := by
  rcases ne_or_eq a o with u | rfl
  · exact h.reflect_from (fun v => (i u v).back h.back) p
  exact h.back (h.reflect_from (fun v => i v q.symm) (r p))

end MandelbrotArea.Periods.Renorm.Coverage.Windows
