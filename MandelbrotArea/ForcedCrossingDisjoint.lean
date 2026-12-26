module

public import MandelbrotArea.ForcedCrossingBasic
import MandelbrotArea.SingleCutAway

/-!
# Two compulsory vertices cannot share a departure edge
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {A : Type*} {R : A → A → Prop} {x y a z : A} {l : ℕ}

/-- Trace the walk backwards from the target. At each vertex there is a
route to the target missing one of the two compulsory vertices. On reaching
the omitted vertex, switch to the route supplied by the opposite exit. -/
public theorem Compulsory.separate (r : ∀ ⦃a c⦄, R a c → R c a) (w : Steps R a l z)
    (i : Compulsory R a z x) (j : Compulsory R a z y) (e : y ∈ exitsTo R z x) :
    x ∉ exitsTo R z y := by
  intro h
  have trace {n : ℕ} {b : A} (s : Steps R a n b) :
      Away R x z b ∨ Away R y z b → False := by
    induction s with
    | refl =>
      rintro (p|q)
      · exact i.2 (p.back r)
      exact j.2 (q.back r)
    | @next _ b _ _ edge ih =>
      intro suffix
      apply ih
      rcases eq_or_ne b x with rfl|hx
      · exact Or.inr (h.2.back r)
      rcases eq_or_ne b y with rfl|hy
      · exact Or.inl (e.2.back r)
      exact suffix.imp (fun p ↦ p.next (r edge) hx) (fun q ↦ q.next (r edge) hy)
  exact trace w (Or.inl (.refl i.1.symm))

end MandelbrotArea.Periods.Renorm.Coverage.Windows
