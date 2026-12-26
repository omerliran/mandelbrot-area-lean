module

public import MandelbrotArea.LaneWordsBasic

/-!
# Bounded choices for a single letter at a marked point
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {m j N q : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {θ : ℝ}

public theorem Layout.letter_choices [Fintype Idx]
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : Cycles m x P) (pos : 0 < m) (e : S.marks = labels m x)
    (b : j ≤ N*(m+1)) (a : 0 < θ) (w₀ : ∀ i, S.width i ≤ q * θ)
    (a₀ : ℂ) :
    ∃ Z : Finset C(I,ℂ), Z.card ≤ q * 2 ^ N ∧
      ∀ τ, S.letter (P ∘ quad x)^[j] θ a₀ τ → ∃ ξ ∈ Z,
        Same ((P ∘ quad x)^[j] ⁻¹' S.marks) τ ξ := by
  have start {τ : C(I,ℂ)} {l : Lane S × Bool}
      (h : τ ∈ Lane.records l (P ∘ quad x)^[j] a₀) :
      (P ∘ quad x)^[j] a₀ = S.chart (Lane.source l) 0 := by
    obtain ⟨p, _, r⟩ := h
    rw [← p]
    exact (r.ends d).1
  by_cases lab : ∃ i, (P ∘ quad x)^[j] a₀ = S.chart i 0
  · obtain ⟨i, hi⟩ := lab
    let := Lane.finite S
    have fin := Set.toFinite (S.outgoing i θ)
    have size : fin.toFinset.card ≤ q :=
      (ncard_eq_toFinset_card _ fin).symm.trans_le (S.selected_degree i a (w₀ i)).1
    obtain ⟨Z, reps⟩ := Classical.axiomOfChoice (fun l => Lane.representatives d c pos e l a₀ b)
    refine ⟨fin.toFinset.biUnion Z, ?_, ?_⟩
    · exact (Finset.card_biUnion_le_card_mul _ _ _ (fun l _ => (reps l).1)).trans
        (Nat.mul_le_mul_right _ size)
    rintro τ ⟨l, sel, recd⟩
    have mem : l ∈ S.outgoing i θ := ⟨sel, label_center d ((start recd).symm.trans hi)⟩
    obtain ⟨ξ, p, same⟩ := (reps l).2.2 τ recd
    exact ⟨ξ, Finset.mem_biUnion.mpr ⟨l, fin.mem_toFinset.mpr mem, p⟩, same⟩
  refine ⟨∅, Nat.zero_le _, ?_⟩
  rintro τ ⟨l, _, recd⟩
  exact (lab ⟨Lane.source l, start recd⟩).elim

end MandelbrotArea.Periods.Renorm.Coverage.Surface
