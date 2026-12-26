module

public import MandelbrotArea.TipCutBasic

/-!
# A positive continuous choice of cut, fixed at both ends
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {W : Set (I × I)} {s : I}

/-- Truncate an endpoint cutoff from below at the common good value.
Only inside the given neighborhood can the chosen value differ from it. -/
public theorem tip_choice {N : Set I} (p : 0 < s) (a : ∀ u, (u,s) ∈ W)
    (o : IsOpen N) (l : (0:I) ∈ N) (r : (1:I) ∈ N) (k : ∀ u ∈ N, ∀ t, (u,t) ∈ W) :
    ∃ f : C(I,I), f 0 = 1 ∧ f 1 = 1 ∧ (∀ u, 0 < f u) ∧ ∀ u, (u,f u) ∈ W := by
  have h : Disjoint Nᶜ ({0,1} : Set I) := by
    apply disjoint_left.mpr
    intro u n e
    simp only [mem_insert_iff, mem_singleton_iff] at e
    rcases e with rfl | rfl
    · exact n l
    · exact n r
  obtain ⟨g, z, e, b⟩ := exists_continuous_zero_one_of_isClosed o.isClosed_compl
    ((Set.finite_singleton (1:I)).insert 0).isClosed h
  let v : I → I := fun u => ⟨g u, b u⟩
  have c : Continuous v := g.continuous.subtype_mk b
  have high (u : I) (m : u ∈ ({0,1} : Set I)) : max s (v u) = 1 := by
    have y : v u = 1 := Subtype.ext (e m)
    rw [y, max_eq_right unitInterval.le_one']
  refine ⟨⟨fun u => max s (v u), continuous_const.max c⟩,
    high 0 (by simp), high 1 (by simp), fun u => p.trans_le (le_max_left _ _), ?_⟩
  intro u
  by_cases m : u ∈ N
  · exact k u m _
  have y : v u = 0 := Subtype.ext (z m)
  change (u,max s (v u)) ∈ W
  rw [y, max_eq_left p.le]
  exact a u

end MandelbrotArea.Periods.Renorm.Coverage.Surface
