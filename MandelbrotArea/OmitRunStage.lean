module

public import MandelbrotArea.OmitRunBasic

/-!
# Testing all sheets through an inverse mark at an actual stage
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {s r : ℝ} {n m j u k₀ N : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ}
  {B : Layout (Fin (m+1))} {ψ φ : ℂ → ℂ} {T : ℕ → ℂ → ℂ} {b₀ : Sizes} {δ : ℝ}

public theorem AtStage.free_test (h : AtStage B x ψ φ s T k₀ u)
    (d : MarkedBlock δ b₀ m n x ψ φ s T k₀ P)
    (e : B.marks = labels m x) (z : u+j ≤ 8*(m+1)) (b : j ≤ N*(m+1))
    (apart : Pairwise (fun i j => Disjoint (B.island i) (B.island j)))
    (i : Fin (m+1)) (a₀ : ℂ) (R : Set (Lane B × Bool)) (p : 0 < r) (q : r < 1/2) :
    ∃ V, StripCost V ((2:ℝ)^N * volume.real (B.rest i R)) ∧
      ∀ G, FromMark (P ∘ quad x)^[j] G (B.side i) r a₀ →
        StripTest (G ∘ (B.side i).lift) (B.freeStrips i R) V := by
  obtain ⟨f,l⟩ := sheetSet_count apart p q d.cycle d.pos e (B.side i) a₀ j
  have count := l.trans (Nat.pow_le_pow_right (by decide) (criticalTimes_bound d.cycle a₀ b))
  obtain ⟨eq,_,miss⟩ := h.exterior d e z
  have c : Differentiable ℂ (quad x)^[j] :=
    fun y => (iterate_entire x j y (mem_univ _)).differentiableAt
  have reg (G) (a : FromMark (P ∘ quad x)^[j] G (B.side i) r a₀) :
      PhysicalSheet B (quad x)^[j] G ∧ StripMap (G ∘ (B.side i).lift) := by
    have v := a.sheet.change eq
    obtain ⟨t,k⟩ := v.regular miss
    exact ⟨v,(B.side i).physical_map t k⟩
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using Layout.sheet_cost i f count c reg R

end MandelbrotArea.Periods.Renorm.Coverage.Surface
