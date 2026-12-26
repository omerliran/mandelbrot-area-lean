module

public import MandelbrotArea.SignedBoxBasic

/-!
# Locations and counts of the punctures in the target layout
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {m n k : ℕ} {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ}
  {δ s₀ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {B : Layout (Fin (m+1))}

public theorem AtStage.raw_post (g : AtStage B x ψ φ s₀ G k 0)
    (d : MarkedBlock δ b₀ m n x ψ φ s₀ G k P) (i : Fin (m+1)) :
    let V := rawPost x (8*(m+1))
    (V ∩ B.island i).Nonempty ∧ (V ∩ B.island i).ncard ≤ 8 ∧
      V ∩ B.island i ⊆ interior (B.island i) := by
  dsimp only
  rw [g.2 i]
  have p := Nat.le_of_lt_succ i.isLt
  obtain ⟨lo,hi⟩ := rawPost_bound d p
  refine ⟨nonempty_of_ncard_ne_zero (Nat.ne_of_gt lo),hi,?_⟩
  rw [rawPost_in_hole d p]
  rintro _ ⟨r,⟨b,e⟩,rfl⟩
  rw [← e]
  exact rawPost_location d (by simpa using b.2)

public theorem AtStage.raw_misses (g : AtStage B x ψ φ s₀ G k 0)
    (d : MarkedBlock δ b₀ m n x ψ φ s₀ G k P) :
    Disjoint B.region (rawPost x (8*(m+1))) := by
  have inside := rawPost_inside d le_rfl le_rfl
  rw [Nat.sub_self] at inside
  rw [g.1]
  exact disjoint_left.mpr fun _ h v => h (interior_subset (inside v))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
