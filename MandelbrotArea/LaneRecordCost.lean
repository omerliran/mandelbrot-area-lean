module

public import MandelbrotArea.LaneRecordBasic
import Mathlib.Tactic.NormNum

/-!
# A common test for all representatives of one recorded lane
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m n j u k₀ : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {B : Layout (Fin (m+1))}
  {ψ φ : ℂ → ℂ} {T : ℕ → ℂ → ℂ} {b₀ : Sizes} {δ s : ℝ}
  {τ : C(I,ℂ)} {f : ↥disk → ℂ}

public theorem AtStage.record_cost (h : AtStage B x ψ φ s T k₀ u)
    (d : MarkedBlock δ b₀ m n x ψ φ s T k₀ P)
    (e : B.marks = labels m x) (z : u+j ≤ 8*(m+1))
    (apart : Pairwise (fun i j => Disjoint (B.island i) (B.island j)))
    {l : Lane B × Bool} (g : Lane.record l (P ∘ quad x)^[j] τ f) :
    ∃ V, StripCost V (l.1.rep.span+2) ∧
      ∀ L J ξ, CappedRun B (P ∘ quad x)^[j] L J ξ →
        (Same ((P ∘ quad x)^[j] ⁻¹' B.marks) τ ξ ∨
        Same ((P ∘ quad x)^[j] ⁻¹' B.marks) τ (backPath ξ)) → Tested V L J := by
  obtain ⟨_, sheet, cls, _⟩ := g
  rw [← Lane.station_span l]
  exact h.single_cost d e z apart (Lane.station l).route sheet cls (by norm_num) (by norm_num)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
