module

public import MandelbrotArea.LiftedFamilyBasic

/-!
# Punctures and the final exterior for a marked layout
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {D : ℂ → Set ℂ} {x : ℂ} {n : ℕ}

public theorem SignedLayout.punctured_layout {m k j : ℕ}
    {S T : Layout (Fin (m+1))} [Fintype (Lane S)]
    {ψ φ : ℂ → ℂ} {δ s₀ : ℝ} {Z : ℕ → ℂ → ℂ} {b₀ : Sizes} {L : ℂ ≃ₜ ℂ}
    (w : SignedLayout S T x L ψ φ s₀ Z k)
    (g : AtStage T x ψ φ s₀ Z k 0)
    (d : MarkedBlock δ b₀ m j x ψ φ s₀ Z k L) :
    PuncturedLayout T (punctured (rawPost x (8*(m+1))) w.radius) w.proj :=
  ⟨w.aux.proj,punctured_open _ _ (rawPost_finite _ _),g.disjoint_islands d,
    fun i => g.omitted d i w.radius⟩

public theorem Layered.final_exterior {m k : ℕ}
    {T : Layout (Fin (m+1))} {ψ φ : ℂ → ℂ} {s₀ : ℝ} {Z : ℕ → ℂ → ℂ} {L : ℂ ≃ₜ ℂ}
    (w : Layered m x L ψ φ s₀ Z k n D)
    (g : AtStage T x ψ φ s₀ Z k 0) :
    (quad x)^[n] ⁻¹' T.region = (⋃ a ∈ markSet m x L n, D a)ᶜ :=
  w.stage_exterior (.inl rfl) le_rfl (by rw [Nat.sub_self]; exact g)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
