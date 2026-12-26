module

public import MandelbrotArea.AnchoredBandBasic

/-!
# Anchoring the clipped ordinary strip in the auxiliary cover
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {i : Idx} {P : ℂ → ℂ}
  {x : ℂ} {n : ℕ} {R r ε : ℝ}

public theorem anchoredBand_exists (b₀ : StripRoom B i (rawPost x n) R r ε)
    (p₀ : 0 < R) (l : rawPost x n ⊆ ball 0 R)
    (q₀ : Projection (punctured (rawPost x n) R) P)
    (e : Disjoint B.region (rawPost x n)) : Nonempty (AnchoredBand B i x n P R) := by
  obtain ⟨z, hz⟩ := (band_connected zero_lt_one).nonempty
  have off : B.strip i z ∈ (rawPost x n)ᶜ := disjoint_left.mp e (B.strip_in i hz)
  have into := radialCut_maps p₀ l le_rfl (lt_two_mul_self p₀) off
  obtain ⟨w, hw, eq⟩ := q₀.onto.ge into
  obtain ⟨Γ, lift, _⟩ := B.anchor i q₀ (rawPost_finite x n) p₀ l e hz hw eq
  exact ⟨⟨Γ, r, ε, b₀, p₀, q₀, lift⟩⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
