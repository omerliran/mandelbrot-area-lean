module

public import MandelbrotArea.SignedStopBasic

/-!
# Recording the signs at the first arrival of a stopped code
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {E : Passage S} {x : ℂ} {Z : Set ℂ}
  {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ} {s : ℝ} {h b₁ j m : ℕ}
  {P : ℂ ≃ₜ ℂ} {Y : ℂ → Finset (List C(I,ℂ))}
  {ι : DiskFrames (markSet m x P j) D χ}
  {Q : ∀ b ∈ markSet m x P j, DiskRoof (D b) Z}

public theorem earlyCode.record
    (q : s ∈ E.trimmed (roofExceptions Q))
    (e : earlyCode ι h b₁ Y (E.leaf s)) (k : (markSet m x P j).Finite)
    (C : ℂ → ℂ → ℂ) :
    ∃ a ∈ labels m x, ∃ c₀ ∈ signedRecords (markSet m x P j) Z D h b₁ (Y a),
      ∃ β, usesRecord E ι Q C a c₀ s β := by
  obtain ⟨a, ha, ξ, hx, len, _, card, _, β, _, ω, m, u, _⟩ := e.arrival k
  have sub := u.marked
  rw [m.reached] at sub
  let R := (Q (stopMark ξ) u.word.ends.2.1.mark).choice
  let signs := railSigns (stopTests Z D ξ) C R u.path
  exact ⟨a, ha, (ξ, signs), ⟨hx, len, card, sub, railSigns_mem _ C R u.path⟩,
    β, q, ω, u, m, rfl⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
