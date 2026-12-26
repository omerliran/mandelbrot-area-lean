module

public import MandelbrotArea.SewContactBasic

/-!
# Propagation by short segments and consecutive contacts
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {α ε : ℝ}

public theorem propagate_short {H : Set ℝ} {P : ℝ → Prop}
    (k : IsCompact H) (l : IsLeast H α) (h : P α) (pos : 0 < ε)
    (o : ∀ s ∈ H, ∀ t ∈ H, s ≤ t → t-s < ε → (P s ↔ P t))
    (e : ∀ s ∈ H, ∀ t ∈ H, s < t → Disjoint H (Ioo s t) → P s → P t) :
    ∀ s ∈ H, P s := by
  refine compact_propagate k l h ?_ e
  intro b hb
  refine ⟨ball b ε, isOpen_ball, mem_ball_self pos, ?_⟩
  rintro d ⟨hd, near⟩
  rcases le_total d b with u | u
  · rw [mem_ball, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr u)] at near
    exact o d hd b hb u near
  rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr u)] at near
  exact (o b hb d hd u near).symm

end MandelbrotArea.Periods.Renorm.Coverage.Surface
