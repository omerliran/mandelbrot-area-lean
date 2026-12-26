module

public import MandelbrotArea.GapStripBasic
import Mathlib.Tactic.Positivity

/-!
# The two labelled strip ends of a capped gap
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {a b x : ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {j m n k : ℕ} {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ} {δ s₀ : ℝ}
  {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {B : Layout (Fin (m+1))}
  {H : ℂ → ℂ} {α β : ℝ} {L : ℝ → ℂ} {i u : Fin (m+1)} {ν : I → ℂ}

public theorem DiskGap.strip_ends (g : DiskGap (markSet m x P j) D L α β a b)
    (c : ContinuousOn L (Icc 0 1)) (l : Layered m x P ψ φ s₀ G k j D)
    (v : AtStage B x ψ φ s₀ G k 0) (d : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (e : B.marks = labels m x) (ι : DiskFrames (markSet m x P j) D χ)
    (e₁ : (P ∘ quad x)^[j] a = (quad x)^[i.val] 0)
    (e₂ : (P ∘ quad x)^[j] b = (quad x)^[u.val] 0)
    (p : RimLift B (P ∘ quad x)^[j] H (g.arc c) ν) :
    ∃ X Y : Side B, X.atLabel i ∧ Y.atLabel u ∧ LowStart X ν ∧ LowFinish Y ν ∧
      FullClass (P ∘ quad x)^[j] H X Y (1/4) (g.path c ι (Subset.refl _)) := by
  have d₀ := l.join (j := j) d.cycle ι le_rfl (by rw [Nat.sub_self]; exact v) e
    (i₁ := i) (i₂ := u) e₁ e₂ (g.middle ι.layer c)
  have left : (P ∘ quad x)^[j] a ∈ B.marks := by rw [e]; exact g.left.mark
  have right : (P ∘ quad x)^[j] b ∈ B.marks := by rw [e]; exact g.right.mark
  obtain ⟨X,Y,xi,yu,start,finish,full⟩ := p.capped (push_cont x P j) d₀ left right
  rw [DiskGap.path,(g.join c ι (Subset.refl _)).same_path d₀]
  exact ⟨X,Y,xi,yu,start,finish,full (1/4) (by positivity)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
