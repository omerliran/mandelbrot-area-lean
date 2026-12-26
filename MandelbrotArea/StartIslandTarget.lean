module

public import MandelbrotArea.StartIslandBasic

/-!
# A starting primary and its rim map to their own target label
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {x : ℂ}

public theorem SignedLayout.primary_target {m k j : ℕ}
    {S T : Layout (Fin (m+1))} [Fintype (Lane S)]
    {ψ φ : ℂ → ℂ} {δ s₀ : ℝ} {Z : ℕ → ℂ → ℂ} {b₀ : Sizes} {L : ℂ ≃ₜ ℂ}
    (w : SignedLayout S T x L ψ φ s₀ Z k)
    (g : AtStage T x ψ φ s₀ Z k 0)
    (d : MarkedBlock δ b₀ m j x ψ φ s₀ Z k L) (i : Fin (m+1)) :
    let a := (quad x)^[i.val] 0
    a ∈ markSet m x L (8*(m+1)) ∧ S.island i = w.disks a ∧
    MapsTo (quad x)^[8*(m+1)] (S.island i) (T.island i) ∧
    MapsTo (quad x)^[8*(m+1)] (frontier (S.island i)) (frontier (T.island i)) := by
  have r := Nat.le_of_lt_succ i.isLt
  have mark : (quad x)^[i.val] 0 ∈ markSet m x L (8*(m+1)) :=
    labels_subset_markSet d.cycle _ ⟨i.val,r,rfl⟩
  have same := (w.stage.2 i).trans (w.layer.primary i.val r).symm
  have target := w.labels _ mark
  rw [MarkedBlock.primary_label (τ := w.label) d (fun a h => (w.labels a h).1) i] at target
  refine ⟨mark,same,?_,?_⟩
  · rw [same]
    exact target.2
  · rw [same,g.2 i]
    intro z h
    simpa only [Nat.sub_self] using (w.layer.rim d le_rfl le_rfl r target.1 h).2.1

end MandelbrotArea.Periods.Renorm.Coverage.Surface
