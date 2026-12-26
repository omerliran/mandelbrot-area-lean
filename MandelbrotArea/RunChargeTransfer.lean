module

public import MandelbrotArea.RunChargeBasic

/-!
# Transferring an actual test interval to a matching physical word
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a b a' b' : ℂ} {P : ℂ ≃ₜ ℂ} {m n h j k : ℕ} {ψ φ : ℂ → ℂ}
  {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L L' : ℝ → ℂ} {α β : ℝ} {cL : ContinuousOn L (Icc 0 1)}
  {cL' : ContinuousOn L' (Icc 0 1)} {ω ω' : List C(I,ℂ)}
  {d : DiskFrames (markSet m x P h) D χ} {S : Layout (Fin (m+1))}

public theorem PhysicalWord.transfer_test {x₁ x₂ : ℂ}
    {p : markSet m x P h ⊆ markSet m x P h}
    (v : PhysicalWord d p cL 0 a 1 b ω)
    (v' : PhysicalWord d p cL' 0 a' 1 b' ω')
    (t : MatchWord (markSet m x P h) ω ω')
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (u : j ≤ h) (w : Layered m x P ψ φ s G k h D)
    (y : AtStage S x ψ φ s G k (h-j)) (e : S.marks = labels m x)
    (g : DiskGap (markSet m x P j) D L α β x₁ x₂)
    (q : g.essential cL d (markSet_mono z.cycle u)) :
    ∃ s t, ∃ r : DiskGap (markSet m x P j) D L' s t x₁ x₂,
      CappedRun S (P ∘ quad x)^[j] L' (Ioo s t) (r.path cL' d (markSet_mono z.cycle u)) ∧
      Same (markSet m x P j) (g.path cL d (markSet_mono z.cycle u))
        (r.path cL' d (markSet_mono z.cycle u)) := by
  obtain ⟨s₁, s₂, _, _, r, _, same⟩ :=
    v.transfer_gap v' (markSet_mono z.cycle u) (z.cycle.count z.pos h).1 t g
      g.left.time.1 g.right.time.2 q
  exact ⟨s₁, s₂, r, r.run cL' w z.cycle d u y e, same⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
