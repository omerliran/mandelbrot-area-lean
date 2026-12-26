module

public import MandelbrotArea.PathRejectBasic

/-!
# Recording an accessible traversal on a leaf with no rejected departures
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {L : ℝ → ℂ} {J : Set ℝ} {τ : C(I,ℂ)}
  {m j : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {α : ℕ → ℝ} {h₀ n₀ : ℕ}

public theorem Significant.advance [Fintype Idx] (v : Significant S (P ∘ quad x)^[j] L J τ)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : Cycles m x P) (e : S.marks = labels m x)
    (t : ¬ S.rejected x P j α h₀ L) (p : n₀ < h₀)
    (a : S.accessible (P ∘ quad x)^[j] α n₀ (τ 0)) :
    S.accessible (P ∘ quad x)^[j] α (n₀+1) (τ 1) ∧
    S.letter (P ∘ quad x)^[j] (α n₀) (τ 0) τ := by
  by_contra h
  refine t ⟨n₀, p, J, τ, v, a, ?_⟩
  intro l sel carry
  exact h ⟨v.1.advance d c e a sel carry, v.1.letter d c e sel carry⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
