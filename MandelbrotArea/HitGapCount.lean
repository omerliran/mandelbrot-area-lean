module

public import MandelbrotArea.HitGapBasic

/-!
# Selecting disjoint tests from distinct targets
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {h : ℕ} {L : ℝ → ℂ} {𝒱 : Set (Set ℂ)} {ρ : ℂ → ℝ}

public theorem tested_targets (k : 𝒱.Finite) (p₀ : h ≤ 𝒱.ncard)
    (R₁ : Set ℂ → Set ℝ → Prop)
    (c : ∀ T ∈ 𝒱, ∃ W, R₁ T W ∧ W ⊆ Ioo 0 1 ∧ Tested ρ L W)
    (d : ∀ T ∈ 𝒱, ∀ Z ∈ 𝒱, T ≠ Z → ∀ V W, R₁ T V → R₁ Z W → Disjoint V W) :
    TestCount ρ L h := by
  let _ := k.fintype
  obtain ⟨T⟩ : Nonempty (Fin h ↪ 𝒱) :=
    Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,fintypeCard_eq_ncard] using p₀)
  choose W r sub test using fun i => c (T i) (T i).property
  refine ⟨W,sub,?_,test⟩
  intro i j e
  have ne : (T i).val ≠ (T j).val := (Subtype.val_injective.comp T.injective).ne e
  exact d _ (T i).property _ (T j).property ne _ _ (r i) (r j)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
