module

public import MandelbrotArea.SlitFoldPass
public import MandelbrotArea.SlitFoldHull

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A local deformation away from the remaining slits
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

/-- It suffices to have a fold supported off the other rays,
with its support allowed in any open neighborhood of the whole ray. -/
@[expose] public def Foldable (M : Set ℂ) (α : C(ℝ,ℂ)) : Prop :=
  ∀ O : Set ℂ, IsOpen O → α '' Ici 0 ⊆ O → ∃ D : C(ℂ,ℂ), Sweeps M (slit α) O D

public theorem Sweeps.omit {O : Set ℂ} (h : Sweeps M S O D₁)
    (l : Disjoint O T) : MapsTo D₁ Tᶜ Tᶜ := by
  intro z y
  by_cases p : z ∈ O
  · exact disjoint_left.mp l (h.stay p)
  rw [h.away p]
  exact y

public theorem Slits.avoid_other (h : Slits m x β i) (a : j ≤ m) (b' : l ≤ m) (n : j ≠ l) :
    Disjoint (β (j+i) '' Ici 0) (β (l+i) '' Ici 0) := by
  rw [disjoint_left]
  rintro _ ⟨t,p,rfl⟩ ⟨s,q,e⟩
  rcases n.lt_or_gt with v|v
  · have d : (t,s) ∈ meetings (β (j+i)) (β (l+i)) := ⟨p,q,e.symm⟩
    rw [h.apart _ _ v b'] at d
    exact d
  · have d : (s,t) ∈ meetings (β (l+i)) (β (j+i)) := ⟨q,p,e⟩
    rw [h.apart _ _ v a] at d
    exact d

/-- A single fold can be chosen to keep points off all other slits
of the window they were already avoiding. -/
public theorem Slits.fold (h : Slits m x β i) (a : j ≤ m)
    (f : Foldable (labels m x) (β (j+i))) :
    ∃ O, ∃ d : C(ℂ,ℂ), Sweeps (labels m x) (slit (β (j+i))) O d ∧
      ∀ l ≤ m, j ≠ l → Disjoint O (slit (β (l+i))) := by
  let Z := (Iic m) \ {j}
  let O := (⋃ l ∈ Z, β (l+i) '' Ici 0)ᶜ
  have c : Z.Finite := (finite_Iic m).sdiff
  have o : IsOpen O := (c.isClosed_biUnion
    (fun l q => ray_closed (h.escape l q.1))).isOpen_compl
  have u : β (j+i) '' Ici 0 ⊆ O := by
    intro z q e
    obtain ⟨l,y,t⟩ := mem_iUnion₂.mp e
    exact disjoint_left.mp (h.avoid_other a y.1 (Ne.symm y.2)) q t
  obtain ⟨d,t⟩ := f O o u
  refine ⟨O,d,t,?_⟩
  intro l y n
  rw [disjoint_left]
  rintro _ k ⟨s,q,rfl⟩
  exact k (mem_iUnion₂.mpr ⟨l,⟨y,n.symm⟩,s,(show 0 < s from q).le,rfl⟩)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
