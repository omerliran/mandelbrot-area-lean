module

public import MandelbrotArea.LaneReachBasic

/-!
# A common test for rejections at accessible marks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m n j u k₀ N h₀ q : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {B : Layout (Fin (m+1))}
  {ψ φ : ℂ → ℂ} {T : ℕ → ℂ → ℂ} {b₀ : Sizes} {δ s θ : ℝ} {α : ℕ → ℝ}

public theorem AtStage.accessible_test (h : AtStage B x ψ φ s T k₀ u)
    (d : MarkedBlock δ b₀ m n x ψ φ s T k₀ P)
    (e : B.marks = labels m x) (z : u+j ≤ 8*(m+1)) (b : j ≤ N*(m+1))
    (apart : Pairwise (fun i j => Disjoint (B.island i) (B.island j)))
    (s₀ : ∀ i, (B.reached (P ∘ quad x)^[j] α h₀ i).Finite ∧
      (B.reached (P ∘ quad x)^[j] α h₀ i).ncard ≤ q)
    (a : 0 ≤ θ) :
    ∃ V, StripCost V ((q:ℝ) * (2:ℝ)^N * (((m+1:ℕ):ℝ) * (4 * Real.exp π + (32/5)*θ))) ∧
      ∀ L J τ, CappedRun B (P ∘ quad x)^[j] L J τ →
        B.accessible (P ∘ quad x)^[j] α h₀ (τ 0) →
        ¬ Peripheral ((P ∘ quad x)^[j] ⁻¹' B.marks) τ →
        (∀ l ∈ B.selected θ, ¬ Lane.carries l ((projectPath x P)^[j] τ)) → Tested V L J := by
  let D (i : Fin (m+1)) := (s₀ i).1.toFinset
  have bound (i) : (D i).card ≤ q :=
    (ncard_eq_toFinset_card _ (s₀ i).1).symm.trans_le (s₀ i).2
  obtain ⟨V, cost, test⟩ := h.rejections d e z b apart bound a
  refine ⟨V, cost, ?_⟩
  rintro L J τ run ⟨i, mem, label⟩ np avoid
  exact test i (τ 0) ((s₀ i).1.mem_toFinset.mpr mem) L J τ run ⟨rfl, label, np, avoid⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
