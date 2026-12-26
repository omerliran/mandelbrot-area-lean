module

public import MandelbrotArea.ActiveMassBasic

/-!
# Counting the active indices at a single coordinate
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {x z : ℂ} {h m n k : ℕ}
  {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ} {δ s₀ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {B A : Layout (Fin (m+1))} {i : Fin (m+1)}
  [Fintype (Lane A)] {w : SignedLayout A B x P ψ φ s₀ G k}
  {κ : Type} [Fintype κ]

public theorem SignedLayout.active_card
    (v : AtStage B x ψ φ s₀ G k 0) (d₀ : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (g : AnchoredBand B i x (8*(m+1)) w.proj w.radius)
    (f : κ → ℂ → ℂ) (p : Injective fun j => f j z) :
    Fintype.card {j // z ∈ g.active A h (f j)} ≤ (4*h+5)*256 :=
  SignedLayout.active_bound (w := w) (z := z) (h := h) v d₀ g
    (fun j : {j // z ∈ g.active A h (f j)} => f j.val)
    (fun _ _ e => Subtype.ext (p e)) (fun j => j.property)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
