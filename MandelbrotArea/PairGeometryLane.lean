module

public import MandelbrotArea.PairGeometryBasic

/-!
# Base lanes for all projected gaps of retained leaves
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m n h j k : ℕ} {ψ φ : ℂ → ℂ} {s δ ε : ℝ}
  {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {d : DiskFrames (markSet m x P h) D χ} {B S : Layout (Fin (m+1))}
  {α₀ : Fin (m+1) → ℝ} {γ : C(I,ℂ)} {F : Set (ℝ → ℂ)}

public theorem retainedLeaves.base_lane
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (u : j ≤ h) (depth : h ≤ 8*(m+1))
    (w : Layered m x P ψ φ s G k h D)
    (y : AtStage S x ψ φ s G k (h-j)) (e : S.marks = labels m x)
    (thin : ThinEnds B S α₀ ε) (small : ε ≤ 1/100)
    (q : γ ∈ projectedGaps d (retainedLeaves d F) j) :
    ∃ l : Lane B × Bool, Lane.carries l γ := by
  obtain ⟨p,L,r,cL,α,β,a,b,g,t,rfl⟩ := q
  obtain ⟨_,_,_,_,expensive,v⟩ := r
  exact (v.lanes_of_gap z u w y e g t expensive depth (y.disjoint_islands z) thin small).1

end MandelbrotArea.Periods.Renorm.Coverage.Surface
