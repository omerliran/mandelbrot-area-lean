module

public import MandelbrotArea.SlitFoldInward

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Apply the folds to separate witnesses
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

/-- The horizontal classes admitting a representative for every
test in this window. The witnesses can all differ. -/
@[expose] public def tests (M : Set ℂ) (β : ℕ → C(ℝ,ℂ)) (i m : ℕ) : Set C(I,ℂ) :=
  {γ | Horizontal M γ ∧ ∀ j ≤ m, Skips M (slit (β (j+i))) γ}

/-- A single map sends every horizontal path off all the open rays.
Its action preserves the class of each path passing the separate
tests. It deforms to the identity on the common complement. -/
public structure Swept (M : Set ℂ) (β : ℕ → C(ℝ,ℂ)) (i m : ℕ) (d : C(ℂ,ℂ)) : Prop where
  away : MapsTo d Mᶜ (uncut M β i m)
  tracks : Tracks M (uncut M β i m) d
  same : ∀ ⦃γ⦄, γ ∈ tests M β i m → Same M γ (d.comp γ)

public theorem Slits.composite (h : Slits m x β i)
    (p : ∀ j ≤ m, Foldable (labels m x) (β (j+i))) :
    ∃ d : C(ℂ,ℂ), Swept (labels m x) β i m d := by
  let M := labels m x
  have step (n : ℕ) (q : n ≤ m+1) :
      ∃ d : C(ℂ,ℂ), MapsTo d Mᶜ Mᶜ ∧ Tracks M (uncut M β i m) d ∧
        (∀ l < n, MapsTo d Mᶜ (slit (β (l+i)))ᶜ) ∧
        ∀ ⦃γ⦄, γ ∈ tests M β i m → Same M γ (d.comp γ) := by
    induction n with
    | zero =>
      exact ⟨ContinuousMap.id ℂ,fun _ e => e,.idle _ _,by simp,
        fun _ y => JoinedIn.refl y.1.2.2⟩
    | succ n ih =>
      have a : n ≤ m := Nat.le_of_succ_le_succ q
      obtain ⟨d,k,r',v,w⟩ := ih (Nat.le_of_lt q)
      obtain ⟨O,D,t,u⟩ := h.fold a (p n a)
      have z := (h.marked n a).free
      refine ⟨D.comp d,t.keep.comp k,r'.combine (t.tracks z a u),?_,?_⟩
      · intro l e
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with b|b
        · subst l
          exact t.clear.comp k
        exact (t.omit (u l (b.le.trans a) b.ne')).comp (v l b)
      intro γ y
      exact (t.preserve z y.1 (y.2 n a)).trans ((w y).post D t.keep)
  obtain ⟨d,k,r',v,w⟩ := step (m+1) le_rfl
  exact ⟨d,fun _ y => ⟨k y,fun j a => v j (Nat.lt_succ_of_le a) y⟩,r',w⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
