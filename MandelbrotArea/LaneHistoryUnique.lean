module

public import MandelbrotArea.LaneHistoryBasic

/-!
# Uniqueness by ordered endpoints for a realized diagram
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m n k : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {X : Set C(I,ℂ)} {K : Set ℂ}
  {ψ φ : ℂ → ℂ} {s r : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {a₀ : ℝ}

public theorem diagram_unique (h : MarkedBlock r b₀ m n x ψ φ s G k P)
    (v : labels m x ⊆ K) (i : (a₀:ℂ) ∉ K)
    (o : Framed (invertAt a₀ '' labels m x) (invertAt a₀ '' K))
    (z : Depicts (labels m x) K X) (y : Realized m x P X) :
    UniqueEnds (labels m x) X := by
  have marks : (labels m x).Nonempty := ⟨0, 0, Nat.zero_le m, rfl⟩
  obtain ⟨α, ribbon, tail, inj, clear⟩ :=
    seed_for_diagram h.cycle.labels_size.1 v marks i o
  obtain ⟨β, rays, rfl⟩ := h.cycle.rays h.pos ribbon.1 tail
  have sub : X ⊆ late (labels m x) β :=
    rays.includes h.cycle h.pos y (fun _ g => z.avoids clear g)
  intro γ η g t
  exact h.unique_of_ribbon rays inj ribbon (sub g) (sub t)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
