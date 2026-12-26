module

public import MandelbrotArea.BaseDiagonalBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# A second folding preserves separate avoidance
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
public theorem Swept.fixed (h : Swept M β i m D₁) (u : c ∈ M) : D₁ c = c := by
  obtain ⟨_,_,_,v,w,_⟩ := h.tracks
  exact (v c (.inl u)).symm.trans (w 1 c u)

/-- Folding a path which is already in the cut plane does not spoil
its separate avoidance witness for S. -/
public theorem Swept.arc (h : Swept M β i m D₁) (u : γ 0 ∈ M) (v : γ 1 ∈ M)
    (r : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∈ uncut M β i m)
    (k : Skips M S γ) : Skips M S (D₁.comp γ) := by
  apply k.change
  apply Same.symm
  apply h.same
  refine ⟨⟨u,v,rfl,rfl,fun t l d => (r t l d).1⟩,?_⟩
  exact fun j p => ⟨γ,JoinedIn.refl ⟨rfl,rfl,fun t l d => (r t l d).1⟩,
    fun t l d => (r t l d).2 j p⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
