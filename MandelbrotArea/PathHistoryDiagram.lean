module

public import MandelbrotArea.PathHistoryBasic

/-!
# Restricting a base diagram to the realized lanes
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {K : Set ℂ} {m n k : ℕ} {ψ φ : ℂ → ℂ}
  {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {B : Layout (Fin (m+1))}
  {a₀ : ℝ} {H : Set (Lane B)}

public theorem Layout.crossing_family (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (apart : Pairwise (fun i j => Disjoint (B.island i) (B.island j)))
    (e : B.marks = labels m x)
    (v : labels m x ⊆ K) (i : (a₀:ℂ) ∉ K)
    (o : Framed (invertAt a₀ '' labels m x) (invertAt a₀ '' K))
    (w : Depicts (labels m x) K (B.carried univ))
    (y : Realized m x P (B.carried H)) :
    CrossingFamily m x P K a₀ (B.carried H) := by
  have d : Depicts (labels m x) K (B.carried H) := by
    rintro γ ⟨l,_,h⟩
    exact w ⟨l,mem_univ _,h⟩
  have u : UniqueEnds B.marks (B.carried H) := by
    rw [e]
    exact diagram_unique z v i o d y
  exact ⟨v,i,o,d,y,fun _ h ↦ Layout.carried_distinct apart u h⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
