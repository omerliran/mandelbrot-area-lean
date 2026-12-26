module

public import MandelbrotArea.VisitPoolBasic

/-!
# Visits of prefixes stopped at one common lifted component
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {E : Passage S} {x : ℂ} {n b₁ : ℕ}
  {U H J : ℂ → ℂ} {J₀ : Set ℝ} {K₀ T₀ : Set ℂ}

public theorem LiftedLane.prefix_pool {B₀ : Layout Idx} {i₀ : Idx} {W : Set ℂ}
    {r₁ : ℝ → ℝ → Prop} [Finite Idx]
    (u₀ : LiftedLane E B₀ x n K₀ U H J J₀ i₀ W) (p : T₀ ∈ B₀.lifted U)
    (q : ∀ s t, r₁ s t → FirstOn E H J₀ T₀ s t)
    (c : ∀ s t, r₁ s t → (E.met B₀ U H s t).Finite ∧ (E.met B₀ U H s t).ncard ≤ b₁) :
    (E.prefixPool B₀ U H r₁).Finite ∧ (E.prefixPool B₀ U H r₁).ncard ≤ 2*b₁ := by
  let V := {s | ∃ t, r₁ s t}
  have total : ∀ s ∈ V, ∃ t, r₁ s t := fun _ h ↦ h
  choose! τ ht using total
  have eq : E.prefixPool B₀ U H r₁ = ⋃ s ∈ V, E.met B₀ U H s (τ s) := by
    ext Z
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨s, t, h, z⟩
      have v : s ∈ V := ⟨t, h⟩
      rw [(q s t h).unique (q s _ (ht s v))] at z
      exact ⟨s, v, z⟩
    · rintro ⟨s, v, z⟩
      exact ⟨s, τ s, ht s v, z⟩
  rw [eq]
  exact u₀.all_visits p (fun s v ↦ q s _ (ht s v)) (fun s v ↦ c s _ (ht s v))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
