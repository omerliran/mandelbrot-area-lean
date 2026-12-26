module

public import MandelbrotArea.DoubleReturnBasic

/-!
# Intermediate return islands and images of filled strips
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m n k i : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ}
  {δ s : ℝ} {b : Sizes} {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
  {S T : Layout (Fin (m+1))}

public theorem AtStage.next_pool (v : AtStage S x ψ φ s G k 0)
    (t₀ : AtStage T x ψ φ s G k (m+1-i)) (l : 0 < i) (p : i ≤ m)
    (a₀ : MarkedBlock δ b m n x ψ φ s G k P) {A : Layout (Fin (m+1))}
    (q : AtStage A x ψ φ s G k (m+1)) :
    (quad x)^[i] '' A.island 0 = T.island ⟨i,Nat.lt_succ_of_le p⟩ :=
  (q.intermediate_piece v a₀ l p).trans (v.turn_island t₀ l p).symm

public theorem image_filled (f g : ℂ → ℂ) (K : Set ℂ) (h : ℝ) :
    f '' filledStrip g K h = filledStrip (f ∘ g) (f '' K) h := by
  rw [filledStrip, filledStrip, image_union, image_image, Function.comp_def]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
