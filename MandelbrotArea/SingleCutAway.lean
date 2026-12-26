module

public import MandelbrotArea.SingleCutBasic

/-!
# Walks avoiding one vertex

An avoiding walk remains a walk after projection, with any collapsed
edges omitted. The omitted vertex must have no other preimage.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {A : Type*} {R S : A → A → Prop} {o a b c : A}

public theorem Away.start (h : Away R o a c) : a ≠ o := by
  induction h with
  | refl i => exact i
  | next _ _ _ ih => exact ih

public theorem Away.finish (h : Away R o a c) : c ≠ o := by
  cases h with
  | refl i => exact i
  | next _ _ i => exact i

public theorem Away.trans (h : Away R o a b) (k : Away R o b c) : Away R o a c := by
  induction k with
  | refl => exact h
  | next _ e i ih => exact ih.next e i

public theorem Away.back (h : Away R o a c)
    (r : ∀ ⦃a c⦄, R a c → R c a) : Away R o c a := by
  induction h with
  | refl i => exact .refl i
  | next d e i ih => exact ((Away.refl i).next (r e) d.finish).trans ih

public theorem Away.map (h : Away R o a c) (f : A → A)
    (v : ∀ ⦃a⦄, a ≠ o → f a ≠ f o)
    (e : ∀ ⦃a c⦄, R a c → S (f a) (f c) ∨ f a = f c) : Away S (f o) (f a) (f c) := by
  induction h with
  | refl i => exact .refl (v i)
  | next _ l i ih =>
    rcases e l with link|same
    · exact ih.next link (v i)
    rwa [← same]

end MandelbrotArea.Periods.Renorm.Coverage.Windows
