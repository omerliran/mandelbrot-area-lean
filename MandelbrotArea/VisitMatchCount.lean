module

public import MandelbrotArea.VisitMatchBasic

/-!
# Counting reached labels via distinct lifted components
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {F : ℂ → ℂ} {D : ℂ → Set ℂ}

public theorem count_reached {L : Finset ℂ} {V : Set (Set ℂ)}
    (u : ∀ a ∈ L, ∃ T ∈ V, MapsTo F T (D a))
    (e : ∀ T ∈ V, ∀ a ∈ L, ∀ z ∈ L, MapsTo F T (D a) → MapsTo F T (D z) → a = z)
    (f : V.Finite) : L.card ≤ V.ncard := by
  choose! T v m using u
  rw [← ncard_coe_finset]
  refine ncard_le_ncard_of_injOn T v ?_ f
  intro a ha z hz eq
  exact e _ (v a ha) a ha z hz (m a ha) (eq.symm ▸ m z hz)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
