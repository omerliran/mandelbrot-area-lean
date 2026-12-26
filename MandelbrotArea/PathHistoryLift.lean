module

public import MandelbrotArea.PathHistoryBasic

/-!
# One-step lifting of projected gaps on the same family of leaves
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m n h j k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ}
  {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {γ : C(I,ℂ)} {F : Set (ℝ → ℂ)} {d : DiskFrames (markSet m x P h) D χ}

public theorem projectedGaps_step (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (u : j < h) (v : γ ∈ projectedGaps d F j) :
    LiftJoin m x P (projectedGaps d F (j+1)) γ := by
  obtain ⟨_, L, member, cL, α, β, a, b, g, active, rfl⟩ := v
  refine g.sewn (p₁ := markSet_mono z.cycle u) (X := projectedGaps d F (j+1))
    (markSet_mono z.cycle (Nat.le_succ j)) (z.cycle.count z.pos (j+1)).1 active ?_
  intro s t y w gap e
  exact gap.projected member e

end MandelbrotArea.Periods.Renorm.Coverage.Surface
