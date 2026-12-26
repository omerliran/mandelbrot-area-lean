module

public import MandelbrotArea.FiniteExteriorLabels
public import MandelbrotArea.FiniteExteriorCycles

/-!
# An iterate lift gives a primary chain
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}
 {u₀ t₀ j₀ i₀ : ℕ}

public theorem Cycles.maps (h : Cycles m x P) :
    MapsTo (P ∘ quad x) (labels m x) (labels m x) := by
  rintro _ ⟨i,p,rfl⟩
  exact ⟨_,Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m)),(h.cycle i p).symm⟩

/-- If the endpoints are primary marks, a lift under the iterate
yields an entire primary chain. Intermediate endpoints are automatic. -/
public theorem Cycles.raw (h : Cycles m x P) (v : Horizontal (labels m x) γ)
    (a : η 0 ∈ labels m x) (b' : η 1 ∈ labels m x)
    (d : ∀ t, (P ∘ quad x)^[j] (η t) = γ t) :
    Pulls m x P γ j η := by
  induction j generalizing η with
  | zero =>
    have e : η = γ := ContinuousMap.ext d
    rw [e]
    exact .zero
  | succ j ih =>
    have u : Pulls m x P γ j (projectPath x P η) :=
      ih (h.maps a) (h.maps b') (fun t => by rw [← d t,iterate_succ_apply]; rfl)
    have hor := u.horizontal v
    have fin : Horizontal (labels m x) η := by
      refine ⟨a,b',rfl,rfl,?_⟩
      exact fun t l r y => hor.2.2.2.2 t l r (h.maps y)
    exact u.step ⟨hor,fin,η,JoinedIn.refl fin.2.2,JoinedIn.refl hor.2.2⟩

/-- A primary lift of a chord between distinct labels cannot have
the class of the chord itself, at any positive iterate. -/
public theorem MarkedBlock.no_return (h : MarkedBlock r b m n x ψ φ s G k P)
    (p : 0 < j) (v : Horizontal (labels m x) γ)
    (z : γ 0 ≠ γ 1) (q : Same (labels m x) η γ)
    (e : ∀ t, (P ∘ quad x)^[j] (η t) = γ t) : False := by
  have t := q.symm.horizontal v
  exact Expires.no_cycle h.life (h.cycle.raw v t.1 t.2.1 e) p q z

/-- When the endpoints are primary and we lift for a full period,
the two actual paths have the same endpoints. -/
public theorem Cycles.period_ends (h : Cycles m x P)
    (a : η 0 ∈ labels m x) (b' : η 1 ∈ labels m x)
    (e : ∀ t, (P ∘ quad x)^[m+1] (η t) = γ t) :
    η 0 = γ 0 ∧ η 1 = γ 1 :=
  ⟨(h.period a).symm.trans (e 0),(h.period b').symm.trans (e 1)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
