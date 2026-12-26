module

public import MandelbrotArea.PaidArcBasic

/-!
# Aligning the auxiliary lift at an interior point of the physical arc
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {j : Idx} {P G F : ℂ → ℂ}
  {K : Set ℂ} {x : ℂ} {n : ℕ} {R : ℝ} {η : C(I,ℂ)} {ζ : I → ℂ} {t₀ : I}

public theorem StripArc.align (f : StripArc B j (quad x)^[n] η ζ)
    (b : ∀ u, (quad x)^[n] (η u) ∈ ball 0 R)
    (g : AnchoredBand B j x n P R)
    (d : Recovered x n P K G F)
    (p₀ : ∀ u, η u ∈ K) (w₀ : t₀ ∈ Ioo 0 1) :
    ∃ Q, Deck P Q ∧ (Q ∘ G) (η t₀) = g.Γ (ζ t₀) := by
  have eq : P (g.Γ (ζ t₀)) = (quad x)^[n] (η t₀) :=
    (g.project (f.into w₀) (f.ball_at b w₀)).trans (f.projects w₀)
  obtain ⟨Q, deck, aligned, _⟩ := d.align g.proj (punctured_open _ _ (rawPost_finite x n))
    (p₀ t₀) (g.lift.into (f.into w₀)) eq
  exact ⟨Q, deck.toDeck, aligned⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
