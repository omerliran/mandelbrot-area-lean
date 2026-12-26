module

public import MandelbrotArea.SlitFoldLocal
public import MandelbrotArea.SlitFoldTracks

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Preserve the common complement throughout each deformation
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

public theorem FromMark.free (a : FromMark M α) : Disjoint M (slit α) := by
  rw [disjoint_left]
  rintro _ z ⟨s,q,rfl⟩
  exact a.avoid s q z

/-- The homotopy also stays off all the other slits at points of
the common complement. -/
public theorem Sweeps.tracks {O : Set ℂ}
    (s : Sweeps M (slit (β (j+i))) O D₁) (n : Disjoint M (slit (β (j+i))))
    (a : j ≤ m) (p : ∀ l ≤ m, j ≠ l → Disjoint O (slit (β (l+i)))) :
    Tracks M (uncut M β i m) D₁ := by
  have out (z : ℂ) (e : z ∈ M ∪ uncut M β i m) : z ∉ slit (β (j+i)) :=
    e.elim (fun y => disjoint_left.mp n y) (fun y => y.2 j a)
  obtain ⟨H,t,b',g,f,k,w,r'⟩ := s.move
  refine ⟨H,t.mono (fun z e => ⟨mem_univ _,out _ e.2⟩),
    fun z e => b' _ (out z e),fun z e => g _ (out z e),f,?_⟩
  intro u z y
  have q := y.2 j a
  have e := k u z y.1 q
  refine ⟨e.1,?_⟩
  intro l h
  rcases eq_or_ne j l with rfl|v
  · exact e.2
  by_cases b : z ∈ O
  · exact disjoint_left.mp (p l h v) (w u z b q)
  rw [r' u z b]
  exact y.2 l h

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
