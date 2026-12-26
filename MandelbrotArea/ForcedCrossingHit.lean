module

public import MandelbrotArea.ForcedCrossingBasic

/-!
# Every walk uses a compulsory exit

Inspect the last edge. If it departs from the compulsory vertex, it is
the required exit. Otherwise the vertex is already compulsory for the
prefix, and the last edge extends its avoiding suffix.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {A : Type*} {R T : A → A → Prop} {x a z : A} {l : ℕ}

public theorem Compulsory.exit (h : Compulsory R a z x)
    (t : ∀ ⦃a b⦄, T a b → R a b) (w : Steps T a l z) :
    ∃ y ∈ exitsTo R z x, T x y := by
  induction w with
  | refl => exact (h.2 (.refl h.1.symm)).elim
  | @next n b c _ e ih =>
    rcases eq_or_ne x b with rfl|p
    · exact ⟨c,⟨t e,.refl h.1.symm⟩,e⟩
    have prev : Compulsory R a b x := ⟨p,fun q => h.2 (q.next (t e) h.1.symm)⟩
    obtain ⟨y,⟨edge,tail⟩,hit⟩ := ih prev
    exact ⟨y,⟨edge,tail.next (t e) h.1.symm⟩,hit⟩

end MandelbrotArea.Periods.Renorm.Coverage.Windows
