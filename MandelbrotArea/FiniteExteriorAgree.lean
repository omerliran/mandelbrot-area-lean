module

public import MandelbrotArea.FiniteExteriorHoles
public import MandelbrotArea.FiniteExteriorTrap

/-!
# The polynomial and the pushed map have identical finite exterior covers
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

public lemma Push.keep (P : ℂ ≃ₜ ℂ) (f : ∀ x ∉ K, P x = x) : MapsTo P K K := by
  intro x a
  by_contra l
  exact l ((P.injective (f _ l)).symm ▸ a)

/-- Agreement on the exterior, even at points projecting to a
boundary circle. All admissible times and target stages use the same
push. -/
public theorem MarkedBlock.agree (h : MarkedBlock r b m n x ψ φ s G k P)
    (p : u₀+t₀ ≤ 8*(m+1)) :
    let D := holes m x ψ φ s G k u₀
    let F := P ∘ quad x
    (F^[t₀]) ⁻¹' D = ((quad x)^[t₀]) ⁻¹' D ∧
    (F^[t₀]) ⁻¹' interior D = ((quad x)^[t₀]) ⁻¹' interior D ∧
    EqOn (F^[t₀]) ((quad x)^[t₀]) (((quad x)^[t₀]) ⁻¹' interior D)ᶜ := by
  obtain ⟨K,_,sub,fix⟩ := h.push.support
  have trap (j : ℕ) (d : j < t₀) :
      MapsTo ((quad x)^[j]) K (interior (holes m x ψ φ s G k u₀)) :=
    (h.trapped (show u₀+j ≤ 8*(m+1) by omega)).mono_left sub
  have keep := Push.keep P fix
  exact ⟨(pushed_agrees fix keep (f := quad x) (n := t₀)
    (fun j d => (trap j d).mono_right interior_subset)).1,pushed_agrees fix keep trap⟩

public theorem MarkedBlock.exterior (h : MarkedBlock r b m n x ψ φ s G k P)
    (p : u₀+t₀ ≤ 8*(m+1)) (v : Over x t₀ η γ)
    (d : ∀ t, γ t ∉ interior (holes m x ψ φ s G k u₀)) :
    ∀ t, (P ∘ quad x)^[t₀] (η t) = γ t := by
  intro t
  apply Eq.trans _ (v t)
  apply (h.agree p).2.2
  change (quad x)^[t₀] (η t) ∉ interior (holes m x ψ φ s G k u₀)
  rw [v t]
  exact d t

/-- The inverse surfaces can be compared by filling. -/
public theorem MarkedBlock.nest (h : MarkedBlock r b m n x ψ φ s G k P)
    (u t j : ℕ) :
    (quad x)^[t] ⁻¹' holes m x ψ φ s G k (u+j) ⊆
    (quad x)^[t+j] ⁻¹' holes m x ψ φ s G k u := by
  intro z p
  rw [Nat.add_comm t j,iterate_add]
  exact h.steps u j (show (quad x)^[t] z ∈ holes m x ψ φ s G k (u+j) from p)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
