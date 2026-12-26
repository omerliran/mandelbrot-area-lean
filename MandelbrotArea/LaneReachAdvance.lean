module

public import MandelbrotArea.LaneReachBasic

/-!
# Reachability after one selected departure
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {L : ℝ → ℂ} {J : Set ℝ}
  {τ : C(I,ℂ)} {m j : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {l : Lane S × Bool}
  {α : ℕ → ℝ} {h₀ : ℕ}

public theorem CappedRun.advance [Fintype Idx]
    (v : CappedRun S (P ∘ quad x)^[j] L J τ)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : Cycles m x P) (e : S.marks = labels m x)
    (a : S.accessible (P ∘ quad x)^[j] α h₀ (τ 0))
    (b : l ∈ S.selected (α h₀)) (k : Lane.carries l ((projectPath x P)^[j] τ)) :
    S.accessible (P ∘ quad x)^[j] α (h₀+1) (τ 1) := by
  obtain ⟨f, recd⟩ := v.record k d c e
  obtain ⟨start, finish⟩ := recd.ends d
  obtain ⟨i, reached, proj⟩ := a
  rw [Layout.label_center d (proj.symm.trans start)] at reached
  refine ⟨Lane.target l, ?_, finish⟩
  rw [Layout.reached, Layout.enlarge]
  refine Or.inr (mem_iUnion₂.mpr ⟨l, ⟨b, rfl⟩, ?_⟩)
  exact mem_iUnion₂.mpr ⟨τ 0, reached, τ, ⟨rfl, f, recd⟩, rfl⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
