module

public import MandelbrotArea.BaseDiagonalBasic
import MandelbrotArea.MarkedJoinWitness

/-!
# Choosing one representative for all late tests

The first path of a dual arc already avoids the fixed window. Uniqueness
in that window transfers every later avoidance witness to one fixed path
with the same ordered endpoints.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m i : ℕ} {x a c : ℂ} {M S : Set ℂ} {P : ℂ ≃ₜ ℂ} {β : ℕ → C(ℝ,ℂ)}

public theorem DualArc.test (d : DualArc M (uncut M β i m) S a c) (u : a ∈ M) (v : c ∈ M) :
    ∃ γ : C(I,ℂ), γ 0 = a ∧ γ 1 = c ∧ γ ∈ tests M β i m ∧ Skips M S γ := by
  obtain ⟨γ,rfl,rfl,h,w⟩ := d
  have free : γ ∈ freePaths M (γ 0) (γ 1) :=
    ⟨rfl,rfl,fun t p q => (h t p q).1⟩
  refine ⟨γ,rfl,rfl,⟨⟨u,v,free⟩,?_⟩,w⟩
  exact fun j hj => ⟨γ,JoinedIn.refl free,fun t p q => (h t p q).2 j hj⟩

public theorem dual_late (t : UniqueEnds (labels m x) (tests (labels m x) β i m))
    (u : a ∈ labels m x) (v : c ∈ labels m x) (e : a ≠ c)
    (d : ∀ᶠ l in atTop, DualArc (labels m x) (uncut (labels m x) β i m) (slit (β l)) a c) :
    webGraph m x P β 0 a c := by
  obtain ⟨_,w⟩ := d.exists
  obtain ⟨γ,b,g,h,_⟩ := w.test u v
  refine ⟨e,γ,b,g,h.1,?_⟩
  filter_upwards [d] with l dl
  obtain ⟨η,b',g',h',s⟩ := dl.test u v
  exact s.change (t h h' (b.trans b'.symm) (g.trans g'.symm))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
