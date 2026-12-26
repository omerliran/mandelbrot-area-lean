module

public import MandelbrotArea.ChosenReturnBasic

/-!
# Identifying the full central fiber inside the chosen return source
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m : ℕ} {x : ℂ} {h : ℝ} {S : Layout (Fin (m+1))}
  {K : Set ℂ} {H : ℂ → ℂ}

public theorem ReturnPair.identify_set (p : ReturnPair S x K h)
    (d : ReturnInverse x m (S.pool 0 h) H)
    (l : ∀ z ∈ K, H ((quad x)^[m+1] z) = quad x z) :
    H '' S.island 0 = quad x '' K ∧ K ⊆ chosenSource x (S.pool 0 h) H ∧
      ∀ z ∈ chosenSource x (S.pool 0 h) H, (quad x)^[m+1] z ∈ S.island 0 → z ∈ K := by
  have eq : H '' S.island 0 = quad x '' K := by
    rw [← p.image, image_image]
    exact Set.image_congr (fun z hz => l z hz)
  refine ⟨eq, ?_, ?_⟩
  · intro z hz
    have a : (quad x)^[m+1] z ∈ S.island 0 := p.image ▸ mem_image_of_mem _ hz
    exact ⟨_, .inl a, l z hz⟩
  · intro z hz a
    rw [← p.full, ← eq]
    exact ⟨_, a, d.back hz⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
