module

public import MandelbrotArea.DiskPairBasic

/-!
# Extra disks avoid the critical value and the closing push
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {Y : Set ℂ} {m n h k : ℕ}
  {ψ φ : ℂ → ℂ} {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}

public theorem extra_support (d : MarkedBlock δ b₀ m n x ψ φ s G k P) (p : h ≤ 8*(m+1))
    (f : ∀ i ≤ m, Disjoint Y (hole m x ψ φ s G k h i)) :
    x ∉ Y ∧ P ⁻¹' Y = Y ∧ ∀ b ∈ Y, P b = b := by
  have value : x ∈ hole m x ψ φ s G k h 1 := by
    simpa [quad] using interior_subset (d.mark (i := 1) d.pos p)
  obtain ⟨K, _, sub, fix⟩ := d.push.support
  have central : K ⊆ hole m x ψ φ s G k h 0 :=
    (sub.trans interior_subset).trans (d.block.frame.piece_anti d.block.slice G 0
      (Nat.add_le_add_left (turns_bound (Nat.zero_le m) p) k))
  have fixed : ∀ b ∈ Y, P b = b := fun b v =>
    fix b (fun u => disjoint_left.mp (f 0 (Nat.zero_le m)) v (central u))
  refine ⟨fun v => disjoint_left.mp (f 1 d.pos) v value, ?_, fixed⟩
  ext b
  rw [mem_preimage]
  constructor
  · intro v
    rwa [P.injective (fixed _ v)] at v
  · intro v
    rwa [fixed _ v]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
