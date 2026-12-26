module

public import MandelbrotArea.GapStripBasic

/-!
# A common lift of a physical gap for the pushed and raw iterates
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {a b x : ℂ} {D : ℂ → Set ℂ} {j m n k : ℕ}
  {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ} {δ s₀ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {B : Layout (Fin (m+1))} {α β : ℝ} {L : ℝ → ℂ}

public theorem DiskGap.lifts (g : DiskGap (markSet m x P j) D L α β a b)
    (c : ContinuousOn L (Icc 0 1)) (l : Layered m x P ψ φ s₀ G k j D)
    (v : AtStage B x ψ φ s₀ G k 0) (d : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (e : B.marks = labels m x) (p : j ≤ 8*(m+1)) :
    ∃ H ν, RimLift B (P ∘ quad x)^[j] H (g.arc c) ν ∧
      RimLift B (quad x)^[j] H (g.arc c) ν := by
  have ext : MapsTo ((quad x)^[j] ∘ g.arc c) (Ioo 0 1) B.region :=
    g.exterior c l le_rfl (.inl rfl) (by rw [Nat.sub_self]; exact v)
  obtain ⟨H, ν, pushed, raw, _⟩ := v.rim_lift d e (j := j) (by rw [Nat.zero_add]; exact p) ext
  exact ⟨H, ν, pushed, raw⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
