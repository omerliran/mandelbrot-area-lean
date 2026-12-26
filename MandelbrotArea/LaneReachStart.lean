module

public import MandelbrotArea.LaneReachBasic

/-!
# A whole number of turns fixes every initial primary mark
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {a₀ : ℂ} {m : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ}

public theorem Layout.accessible_zero
    (c : Cycles m x P) (e : S.marks = labels m x) (a : a₀ ∈ labels m x)
    (N : ℕ) (α : ℕ → ℝ) :
    S.accessible (P ∘ quad x)^[N*(m+1)] α 0 a₀ := by
  obtain ⟨i,h⟩ : a₀ ∈ S.marks := e.symm ▸ a
  refine ⟨i,?_,?_⟩
  · rw [Layout.reached]
    exact mem_singleton_iff.mpr h.symm
  rw [Nat.mul_comm N,iterate_mul,iterate_fixed (c.period a)]
  exact h.symm

end MandelbrotArea.Periods.Renorm.Coverage.Surface
