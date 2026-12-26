module

public import MandelbrotArea.BoundaryTrailBasic
public import MandelbrotArea.BoundaryTrailFirst
import MandelbrotArea.BoundaryTrailCuts

/-!
# Comparison of terminal cuts at adjacent targets
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k l N J d e : ℕ} {E V Y Y' : Set ℂ} {x : ℂ} {ψ : ℂ → ℂ}

/-- The two failure depths differ by at most one. In the unequal
case the inclusion of the terminal cuts runs in the opposite direction
to the inclusion of the targets. -/
public lemma FirstOut.compare (h : FirstOut m x Y d) (t : FirstOut m x Y' e)
    (v : dyn x m ≠ 0) (a : Inner m x E V Y) (s : Y' ⊆ Y)
    (w : E ∩ (normalized m x) ⁻¹' Y ⊆ Y') (p : 2 ≤ e) :
    terminal m x Y d ⊆ terminal m x Y' e ∨ terminal m x Y' e ⊆ terminal m x Y d := by
  have u : e ≤ d := h.depth (fun i hi ↦ s (t.before i hi))
  have l : d ≤ e+1 := by
    apply le_of_not_gt
    intro k
    apply t.out
    apply w
    refine ⟨a.sub (h.before e (by omega)),?_⟩
    rw [mem_preimage,← mark_next v]
    exact h.before _ k
  rcases u.eq_or_lt with rfl|q
  · exact Or.inr (cut_mono s le_rfl)
  left
  unfold terminal
  rw [show d-2 = e-2+1 by omega]
  exact a.deeper w _

private lemma cut_add : cut m x (cut m x Y i) k = cut m x Y (i+k) := by
  ext z
  constructor
  · intro h j q
    rcases le_total j k with p|p
    · exact cut_sub (h j p)
    have t := h k le_rfl (j-k) (by omega)
    rwa [← iterate_add_apply,Nat.sub_add_cancel p] at t
  intro h j p l q
  rw [← iterate_add_apply]
  exact h _ (by omega)

/-- Beginning with a deeper target advances the first failure by that
many steps and leaves the terminal disk unchanged. -/
public lemma FirstOut.cut (h : FirstOut m x Y d) (v : dyn x m ≠ 0) (p : i+2 ≤ d) :
    FirstOut m x (cut m x Y i) (d-i) ∧
      terminal m x (cut m x Y i) (d-i) = terminal m x Y d := by
  refine ⟨⟨fun j q ↦ (cut_mark v).mpr (fun l u ↦ h.before _ (by omega)),?_⟩,?_⟩
  · intro b
    have a := (cut_mark v).mp b i le_rfl
    rw [Nat.sub_add_cancel (show i ≤ d by omega)] at a
    exact h.out a
  unfold terminal
  rw [cut_add,show i+(d-i-2) = d-2 by omega]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
