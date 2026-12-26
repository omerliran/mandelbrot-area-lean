module

public import MandelbrotArea.SignedStopBasic

/-!
# Target labels for the physical disks of a stopped word
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {D : ℂ → Set ℂ} {j m k : ℕ}
  {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ} {s₀ : ℝ} {G : ℕ → ℂ → ℂ}
  {B : Layout (Fin (m+1))}

public theorem Layered.target (l : Layered m x P ψ φ s₀ G k j D)
    (g : AtStage B x ψ φ s₀ G k 0) :
    ∃ τ : ℂ → Fin (m+1), ∀ a ∈ markSet m x P j,
      (P ∘ quad x)^[j] a = (quad x)^[(τ a).val] 0 ∧
      MapsTo (quad x)^[j] (D a) (B.island (τ a)) := by
  let label (i : Fin (m+1)) := (quad x)^[i.val] 0
  refine ⟨fun a => invFun label ((P ∘ quad x)^[j] a), ?_⟩
  intro a h
  obtain ⟨i,r,e⟩ := h
  have hit : (P ∘ quad x)^[j] a ∈ range label := ⟨⟨i,Nat.lt_succ_of_le r⟩,e⟩
  have b := (invFun_eq hit).symm
  refine ⟨b,?_⟩
  rw [g.2]
  simpa only [Nat.sub_self] using
    l.mapsTo_hole (.inl rfl) le_rfl (Nat.le_of_lt_succ (invFun label _).isLt) b

end MandelbrotArea.Periods.Renorm.Coverage.Surface
