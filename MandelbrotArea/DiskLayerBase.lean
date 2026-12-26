module

public import MandelbrotArea.DiskLayerBasic

/-!
# The initial disk layer indexed by the primary marks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m n k : ℕ} {ψ φ : ℂ → ℂ}
  {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}

public theorem initial_layer (d : MarkedBlock δ b₀ m n x ψ φ s G k P) :
    ∃ D, DiskLayer (labels m x) D ∧ HasPrimaries m x ψ φ s G k 0 D := by
  let D (a : ℂ) := {z | ∃ i ≤ m, (quad x)^[i] 0 = a ∧ z ∈ hole m x ψ φ s G k 0 i}
  have prim : HasPrimaries m x ψ φ s G k 0 D := by
    intro i hi
    ext z
    constructor
    · rintro ⟨j, hj, eq, hz⟩
      obtain rfl := d.cycle.distinct hj hi eq
      exact hz
    exact fun hz => ⟨i, hi, rfl, hz⟩
  refine ⟨D, ⟨?_, ?_⟩, prim⟩
  · rintro _ ⟨i, hi, rfl⟩
    rw [prim i hi]
    exact primary_chart d hi (Nat.zero_le _)
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ ne
  rw [prim i hi, prim j hj]
  exact d.hole_disjoint hi hj (fun eq => ne (by rw [eq])) 0 0

end MandelbrotArea.Periods.Renorm.Coverage.Surface
