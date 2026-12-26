module

public import MandelbrotArea.SewBlockBasic

/-!
# Transporting a sewn block through a matching word
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {K M : Set ℂ} {γ : C(I,ℂ)} {ω ω' : List C(I,ℂ)}

public theorem SewBlock.transfer (h : SewBlock (M \ K) ω γ)
    (i : K ⊆ M) (v : MatchWord M ω ω') :
    ∃ η, SewBlock (M \ K) ω' η ∧ Same K γ η := by
  unfold MatchWord at v
  induction h generalizing ω' with
  | single γ =>
    cases v with
    | cons head tail =>
      cases tail
      exact ⟨_, .single _, head.shrink i⟩
  | cons _ q j ih =>
    cases v with
    | cons head tail =>
      obtain ⟨η, block, same⟩ := ih tail
      have seam := head.one.trans (q.trans same.zero.symm)
      exact ⟨_, .cons block seam (head.one.symm ▸ j),
        (head.shrink i).splice same q seam j.2⟩

public theorem MatchWord.split_left {l r : List C(I,ℂ)}
    (v : MatchWord M (l ++ r) ω') :
    ∃ l' r', ω' = l' ++ r' ∧ MatchWord M l l' ∧ MatchWord M r r' := by
  unfold MatchWord at v ⊢
  induction l generalizing ω' with
  | nil => exact ⟨[], ω', rfl, .nil, v⟩
  | cons γ l ih =>
    rw [List.cons_append] at v
    cases v with
    | cons head tail =>
      obtain ⟨l', r', rfl, left, right⟩ := ih tail
      exact ⟨_ :: l', r', rfl, .cons head left, right⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
