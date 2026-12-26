module

public import MandelbrotArea.BoxStopBasic

/-!
# Full codes and stopped prefixes outside the scan loss
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a b : ℂ} {P : ℂ ≃ₜ ℂ} {m n k h₀ : ℕ} {ψ φ : ℂ → ℂ} {s δ θ : ℝ}
  {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {B : Layout (Fin (m+1))} {Z₁ : ℂ → Finset (List C(I,ℂ))} {L : ℝ → ℂ}

public theorem pool_class
    {d : DiskFrames (markSet m x P (8*(m+1))) D χ}
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (w : Layered m x P ψ φ s G k (8*(m+1)) D)
    (t : AtStage B x ψ φ s G k 0)
    (c : ∀ i, B.chart i 0 = (quad x)^[i.val] 0)
    (u : B.codePool x P m h₀ θ Z₁)
    (v : ContinuousOn L (Icc 0 1))
    (l : DiskHit (markSet m x P 0) D L 0 a)
    (j : DiskHit (markSet m x P 0) D L 1 b)
    (e : ¬ B.scanLoss x P m h₀ θ L) :
    fullCode d Z₁ L ∨ earlyCode d h₀ (visitLimit (2^8) h₀) Z₁ L := by
  have p := markSet_mono z.cycle (Nat.zero_le (8*(m+1)))
  obtain ⟨word, hw, linked, traversals, _⟩ := w.record z d le_rfl
    (by rw [Nat.sub_self]; exact t) (AtStage.marks_eq c) v (l.enlarge p) (j.enlarge p)
  obtain ⟨part, stop, len, code, hc, matchCode⟩ :=
    (u a l.mark).2 L word linked traversals e
  rcases stop with rfl | hs
  · exact Or.inl ⟨a, b, l, j, code, hc, v, _, hw, matchCode⟩
  · exact Or.inr ⟨a, b, l, j, v, word, part, hw, hs, len, code, hc, matchCode⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
