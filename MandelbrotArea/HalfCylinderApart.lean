module

public import MandelbrotArea.HalfCylinderBasic

/-!
# Distinct ideal intervals of a collar family have disjoint closures
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {U A J : Set ℂ} {P u v : ℂ → ℂ}
  {Idx : Type} {𝒞 : Idx → ℂ → ℂ} {Rₛ eₛ : Idx → ℝ} {i j : Idx}

public theorem Collars.apart (d : Collars U 𝒞 Rₛ eₛ) (p₀ : Projection U P) (o : IsOpen U)
    (a : EndLift P (𝒞 i) (eₛ i) u) (b₀ : EndLift P (𝒞 j) (eₛ j) v) :
    (i = j ∧ shore u = shore v) ∨ Disjoint (closure (shore u)) (closure (shore v)) := by
  by_cases s : Disjoint (shore u) (shore v)
  · obtain ⟨m,l,r⟩ := d.third i j
    obtain ⟨w,c⟩ := (d.port m).has_lift p₀ o
    exact Or.inr (a.separate b₀ (d.port i) (d.port j) p₀ o s c.toBank
      (a.different c (d.separate l)) (b₀.different c (d.separate r)))
  have e : i = j := by
    by_contra h
    exact s (a.different b₀ (d.separate h))
  subst j
  have y := a.alternative b₀ (d.port i) p₀ o (ClosedDeck.identity P)
  rw [image_id] at y
  exact Or.inl ⟨rfl,y.resolve_right s⟩

public theorem Collars.closed_apart (d : Collars U 𝒞 Rₛ eₛ) (p₀ : Projection U P) (o : IsOpen U)
    (s₀ : A ∈ ideals P 𝒞 eₛ) (s₁ : J ∈ ideals P 𝒞 eₛ) (m : A ≠ J) :
    Disjoint (closure A) (closure J) := by
  obtain ⟨i,u,a,rfl⟩ := s₀
  obtain ⟨j,v,b,rfl⟩ := s₁
  exact (d.apart p₀ o a b).resolve_left (fun e => m e.2)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
