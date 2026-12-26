module

public import MandelbrotArea.ReturnIslandsBasic

/-!
# Pulling a point of the exterior through the return stages
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m n k u i : ℕ} {x z : ℂ} {ψ φ : ℂ → ℂ}
  {δ s : ℝ} {b : Sizes} {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
  {S T : Layout (Fin (m+1))}

public theorem AtStage.pull_region (v : AtStage S x ψ φ s G k 0)
    (q : AtStage T x ψ φ s G k u)
    (d : MarkedBlock δ b m n x ψ φ s G k P)
    (l : (quad x)^[u] z ∈ S.region) : z ∈ T.region := by
  have forward := d.steps 0 u
  rw [Nat.zero_add] at forward
  rw [v.1] at l
  rw [q.1]
  exact fun hz => l (forward hz)

public theorem AtStage.image_region (v : AtStage S x ψ φ s G k 0)
    (q : AtStage T x ψ φ s G k (m+1-i))
    (d : MarkedBlock δ b m n x ψ φ s G k P)
    (p : i ≤ m+1) (l : (quad x)^[m+1] z ∈ S.region) :
    (quad x)^[i] z ∈ T.region := by
  apply v.pull_region q d
  rwa [← iterate_add_apply, Nat.sub_add_cancel p]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
