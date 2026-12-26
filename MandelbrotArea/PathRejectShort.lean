module

public import MandelbrotArea.PathRejectBasic
import Mathlib.Tactic.Choose

/-!
# A common strip test for all rejected leaves
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m n j u k₀ N h₀ : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {B : Layout (Fin (m+1))}
  {ψ φ : ℂ → ℂ} {T : ℕ → ℂ → ℂ} {b₀ : Sizes} {δ s : ℝ}
  {α : ℕ → ℝ} {u₀ : ℕ → ℕ}

public theorem AtStage.rejected_test (h : AtStage B x ψ φ s T k₀ u)
    (d : MarkedBlock δ b₀ m n x ψ φ s T k₀ P)
    (e : B.marks = labels m x) (z : u+j ≤ 8*(m+1)) (b : j ≤ N*(m+1))
    (apart : Pairwise (fun i j => Disjoint (B.island i) (B.island j)))
    (p₀ : ∀ i < h₀, 0 < α i) (w₀ : ∀ i < h₀, ∀ l, B.width l ≤ (u₀ i:ℝ) * α i) :
    ∃ V, StripCost V ((∑ i : Fin h₀, (reachBound (2^N) u₀ i:ℝ) * (2:ℝ)^N *
        (((m+1:ℕ):ℝ) * (4 * Real.exp π + (32/5)*α i)))) ∧
      ∀ L, B.rejected x P j α h₀ L → TestCount V L 1 := by
  have size (i : Fin h₀) := Layout.reached_size (h₀ := i.val) (α := α) (u₀ := u₀)
    apart d.cycle d.pos e b (fun t lt => p₀ t (lt.trans i.isLt))
      (fun t lt => w₀ t (lt.trans i.isLt))
  choose U c tests using fun i : Fin h₀ =>
    h.accessible_test d e z b apart (size i) (p₀ i i.isLt).le
  obtain ⟨cost, major⟩ := StripCost.sum (r := fun i : Fin h₀ =>
    (reachBound (2^N) u₀ i:ℝ) * (2:ℝ)^N * (((m+1:ℕ):ℝ) * (4 * Real.exp π + (32/5)*α i))) c
  refine ⟨_, cost, ?_⟩
  rintro L ⟨i, lt, J, τ, ⟨run, sub, np⟩, acc, avoid⟩
  have test := tests ⟨i,lt⟩ L J τ run acc np avoid
  exact (test.increase (major ⟨i,lt⟩)).single sub

end MandelbrotArea.Periods.Renorm.Coverage.Surface
