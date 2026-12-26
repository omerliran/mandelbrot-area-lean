module

public import MandelbrotArea.SignedBoxBasic

/-!
# Realizing a signed record with the prescribed number of visited disks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ} {s β : ℝ}
  {h b₁ m : ℕ} {P : ℂ ≃ₜ ℂ} {B A : Layout (Fin (m+1))}
  {Y : ℂ → Finset (List C(I,ℂ))} {H : ℂ → ℂ} {c₀ : List C(I,ℂ) × Set ℂ}
  {f₀ : DiskFrames (markSet m x P (8*(m+1))) D χ}
  {F₀ : ∀ b ∈ markSet m x P (8*(m+1)), DiskRoof (D b) (rawBad x (8*(m+1)))}
  {τ : ℂ → Fin (m+1)} {N : ℕ}

public theorem SignedLane.realize {E : Passage A}
    (l : SignedLane E f₀ F₀ B τ H h b₁ N Y)
    (r₀ : c₀ ∈ l.records)
    (u : usesRecord E f₀ F₀ l.choice l.start c₀ s β)
    (k : (markSet m x P (8*(m+1))).Finite) :
    ∃ ω, ∃ h' : s ∈ E.trimmed (roofExceptions F₀),
      Arrival f₀ (Subset.refl _) (Passage.leaf_cont (Passage.trimmed_base h')) 0
        l.start β (stopMark c₀.1) ω ∧
      MatchWord (markSet m x P (8*(m+1))) ω c₀.1 ∧
      ω.length < b₁ ∧ (reachedMarks ω (stopMark c₀.1)).card = h+1 ∧
      (↑(reachedMarks ω (stopMark c₀.1)) : Set ℂ) ⊆ markSet m x P (8*(m+1)) := by
  rw [l.valid] at r₀
  obtain ⟨h',ω,v,e,_⟩ := u
  refine ⟨ω,h',v,e,?_,?_,v.reached_sub k⟩
  · rw [e.stop.2.2]
    exact r₀.2.1
  · rw [e.reached]
    exact r₀.2.2.1

end MandelbrotArea.Periods.Renorm.Coverage.Surface
