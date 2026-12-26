module

public import MandelbrotArea.DoubleReturnBasic

/-!
# The return strip stays in the exterior at each intermediate stage
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m n k i : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ}
  {δ h s : ℝ} {b : Sizes} {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
  {S T : Layout (Fin (m+1))} {K : Set ℂ} {H g : ℂ → ℂ}

public theorem ReturnStrip.along (d : ReturnStrip S x K h H g)
    (a₀ : MarkedBlock δ b m n x ψ φ s G k P)
    (v₀ : AtStage S x ψ φ s G k 0)
    (v : AtStage T x ψ φ s G k (m+1-i)) (p : i ≤ m+1) :
    MapsTo ((quad x)^[i] ∘ g) (band 1) T.region := by
  intro z hz
  apply v₀.image_region v a₀ p
  rw [d.over.over z hz]
  exact S.strip_in 0 hz

public theorem ReturnStrip.into (d : ReturnStrip S x K h H g)
    (a₀ : MarkedBlock δ b m n x ψ φ s G k P)
    (v₀ : AtStage S x ψ φ s G k 0)
    (v : AtStage T x ψ φ s G k (m+1)) :
    MapsTo g (band 1) T.region :=
  d.along (i := 0) a₀ v₀ v (Nat.zero_le _)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
