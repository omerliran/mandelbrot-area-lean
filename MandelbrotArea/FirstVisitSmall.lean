module

public import MandelbrotArea.FirstVisitBasic

/-!
# Bounding every closed prefix ending at an early first visit
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G : ℂ → ℂ} {U T Y : Set ℂ} {x : ℂ} {n h : ℕ} {i : Idx}
  {s t : ℝ} {𝒱 : Set (Set ℂ)} {θ₁ : Set ℂ → ℝ}

public theorem HitTimes.early (d : HitTimes E B P G s t θ₁)
    (l : LiftedLane E B x n U P G F J i Y) (j : s ∈ J) (p₀ : t ≤ 1)
    (k : 𝒱.Finite) (h₀ : 𝒱.ncard = h+1)
    (a₀ : T ∈ 𝒱) (a₁ : T ∈ E.met B P G s t) (a₂ : T ≠ Y)
    (b₀ : ∀ Z ∈ E.met B P G s t, θ₁ Z < θ₁ T → Z ∈ 𝒱) :
    EarlyHit E B P G J h T s (θ₁ T) := by
  have time := d.time T a₁
  have hit := d.hits T a₁
  have pos : 0 < θ₁ T := by
    refine lt_of_le_of_ne time.1 fun eq => ?_
    rw [← eq] at hit
    exact disjoint_left.mp (l.layout.disjoint a₁.1 l.start.lifted a₂) hit (l.start.feet (l.sub j))
  have sub : E.met B P G s (θ₁ T) ⊆ 𝒱 := by
    rintro Z ⟨lift, u, hu, hz⟩
    by_cases eq : Z = T
    · exact eq.symm ▸ a₀
    have before : u < θ₁ T := by
      refine lt_of_le_of_ne hu.2 fun same => ?_
      rw [same] at hz
      exact disjoint_left.mp (l.layout.disjoint lift a₁.1 eq) hz hit
    have met : Z ∈ E.met B P G s t := ⟨lift, u, ⟨hu.1, hu.2.trans time.2⟩, hz⟩
    exact b₀ Z met (lt_of_not_ge fun le => d.before Z met u ⟨hu.1, before.trans_le le⟩ hz)
  exact ⟨a₁.1, ⟨j, ⟨pos, time.2.trans p₀⟩, hit, d.before T a₁⟩,
    k.subset sub, (ncard_le_ncard sub k).trans_eq h₀⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
