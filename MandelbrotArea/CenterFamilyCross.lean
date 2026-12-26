module

public import MandelbrotArea.CenterFamilyBasic

/-!
# Common crossing centers from one occupied code
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a b : ℂ} {P : ℂ ≃ₜ ℂ} {K : Set ℂ} {m n h k : ℕ} {ψ φ : ℂ → ℂ}
  {s δ a₀ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {X : Set C(I,ℂ)} {F : Set (ℝ → ℂ)} {d : DiskFrames (markSet m x P h) D χ}
  {Z : Finset (List C(I,ℂ))}

public theorem costlyLeaves.crossings
    (pos : (costlyLeaves d F a b Z).Nonempty)
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (u : 4*(m+1) ≤ h) (fam : CrossingFamily m x P K a₀ X)
    (sub : projectedGaps d F (4*(m+1)) ⊆ X)
    (l : a ∈ labels m x) (r : b ∈ labels m x) (ne : a ≠ b) :
    DistinctEndsUp m x P X (4*(m+1)) ∧
    ∃ (V : Finset ℂ) (E : ℂ → Set ℂ), 16 ≤ V.card ∧
      Crossings (strand x P X (4*(m+1))) a b (P ∘ quad x)^[4*(m+1)] V E := by
  obtain ⟨L, member, _, _, _, leaf⟩ := pos
  obtain ⟨_, word⟩ := leaf.refine_marks z u l r
  exact word.sixteen fam member sub z l r ne

public theorem usedCodes.nonempty (pos : (costlyLeaves d F a b Z).Nonempty) :
    Nonempty ↥(usedCodes d F a b Z) := by
  obtain ⟨_, leaf⟩ := pos
  obtain ⟨ω, member, _⟩ := costlyLeaves.used leaf
  exact ⟨⟨ω, member⟩⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
