module

public import MandelbrotArea.SeedStripSeed
public import MandelbrotArea.SeedStripDetour
public import MandelbrotArea.SeedStripSegment
public import MandelbrotArea.SeedStripContact
public import MandelbrotArea.SeedStripPlace

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Construct a seed from a framed diagram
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
 {u₀ t₀ j₀ i₀ : ℕ}  {a₁ a₂ : C(ℝ,ℂ)} {β : ℕ → C(ℝ,ℂ)} {s₁ s₂ t₁ t₂ : ℝ}
  {X Y Z : Set C(I,ℂ)} {ρ τ : C(I,ℂ)} {a' b' : ℂ}
  {α : C(ℝ,ℂ)} {D₁ D₂ : C(ℂ,ℂ)} {A₀ A₁ : I × I → ℂ} {v w : I}
  {C₀ C₁ : ℝ × ℝ → ℂ} {ε : ℝ} {B₀ B₁ : C(Icc (0:ℝ) ε, C(I,ℂ))}
  {a₀ : ℝ} {T₀ : ℂ ≃ₜ ℂ}

/-- In a framed diagram the component at infinity reaches a
mark and leaves space there for a straight short segment. -/
public theorem Framed.segment (h : Framed M K) (v : M ⊆ K) (u : M.Nonempty)
    (i : (0:ℂ) ∉ K) :
    ∃ z ∈ M, ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, z + d*(t:ℂ) ∈
      connectedComponentIn Kᶜ (0:ℂ) := by
  obtain ⟨z,y,j⟩ := exposed_mark h.compact (u.mono v) i h.arcs h.sides
  exact ⟨z,y,(h.radial z y).segment h.compact.isClosed i (v y) j⟩

/-- An access with all the properties needed for distance doubling,
from the local structure of the given diagram after inversion. -/
public theorem seed_for_diagram (f : M.Finite) (v : M ⊆ K) (u : M.Nonempty)
    (i : (a₀:ℂ) ∉ K) (h : Framed (invertAt a₀ '' M) (invertAt a₀ '' K)) :
    ∃ α : C(ℝ,ℂ), Ribbon M α ∧ (∀ᶠ t : ℝ in atTop, α t = -(t:ℂ)) ∧
      InjOn α (Ici 0) ∧ Disjoint K (slit α) := by
  have n : (0:ℂ) ∉ invertAt a₀ '' K := by
    rintro ⟨z,l,d⟩
    have e := congrArg (undoAt a₀) d
    rw [undo_invert] at e
    exact i ((show z = (a₀:ℂ) by simpa [undoAt] using e) ▸ l)
  obtain ⟨z,y,d,p,q⟩ := h.segment (image_mono v) (u.image _) n
  let U := connectedComponentIn (invertAt a₀ '' K)ᶜ (0:ℂ)
  have o : IsOpen U := h.compact.isClosed.isOpen_compl.connectedComponentIn
  have b : Disjoint U (invertAt a₀ '' K) :=
    disjoint_left.mpr (fun _ e => connectedComponentIn_subset _ _ e)
  obtain ⟨L,T₀,a⟩ := place_strip f v o isPreconnected_connectedComponentIn
    (mem_connectedComponentIn n) b y p q
  obtain ⟨α,m,c,s,j,k⟩ := a.seed
  exact ⟨α,⟨m,L,seedMap a₀ T₀,c,a.bypass c⟩,s,j,k⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
