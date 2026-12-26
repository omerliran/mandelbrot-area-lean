module

public import MandelbrotArea.TraceScanBasic

/-!
# Stopping a linked list when a new disk is reached
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {h : ℕ} {a₀ : ℂ} {w : List C(I,ℂ)} {ρ : C(I,ℂ)}

private theorem linked_before_last (c : LinkedFrom a₀ (w ++ [ρ])) :
    LinkedFrom a₀ w ∧ (w = [] ∨ ∃ u τ, w = u ++ [τ] ∧ τ 1 = ρ 0) := by
  induction w generalizing a₀ with
  | nil => exact ⟨by simp [LinkedFrom, Follows], Or.inl rfl⟩
  | cons ξ w ih =>
    change ξ 0 = a₀ ∧ LinkedFrom (ξ 1) (w ++ [ρ]) at c
    obtain ⟨k, l⟩ := ih c.2
    refine ⟨⟨c.1, k⟩, Or.inr ?_⟩
    rcases l with rfl | ⟨u, τ, rfl, p⟩
    · exact ⟨[], ξ, rfl, c.2.1.symm⟩
    · exact ⟨ξ :: u, τ, rfl, p⟩

public theorem stop_prefix (p₀ : 0 < h) (b : h < (sourcesOf w).card)
    (c : LinkedFrom a₀ w) :
    ∃ u τ, List.IsPrefix (u ++ [τ]) w ∧ (sourcesOf (u ++ [τ])).card = h ∧
      τ 1 ∉ sourcesOf (u ++ [τ]) := by
  induction w using List.reverseRecOn with
  | nil => simp [sourcesOf] at b
  | append_singleton w ρ ih =>
    obtain ⟨k, l⟩ := linked_before_last c
    by_cases earlier : h < (sourcesOf w).card
    · obtain ⟨u, τ, m, e, d⟩ := ih earlier k
      exact ⟨u, τ, m.trans (List.prefix_append _ _), e, d⟩
    have step : sourcesOf (w ++ [ρ]) = insert (ρ 0) (sourcesOf w) := by
      simp [sourcesOf]
    rw [step] at b
    have fresh : ρ 0 ∉ sourcesOf w := by
      intro m
      rw [Finset.insert_eq_of_mem m] at b
      exact earlier b
    rw [Finset.card_insert_of_notMem fresh] at b
    have count : (sourcesOf w).card = h := by omega
    rcases l with rfl | ⟨u, τ, rfl, e⟩
    · simp [sourcesOf] at count
      omega
    exact ⟨u, τ, List.prefix_append _ _, count, by rwa [e]⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
