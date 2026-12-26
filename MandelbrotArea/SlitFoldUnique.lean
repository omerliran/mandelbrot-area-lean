module

public import MandelbrotArea.SlitFoldComposite
public import MandelbrotArea.SlitFoldCompare

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Endpoint uniqueness from local deformations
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

/-- Two paths passing the separate tests in one complete window
have the same class whenever their ordered endpoints agree. -/
public theorem Slits.unique (h : Slits m x β i) (a : (labels m x).Finite)
    (p : ∀ j ≤ m, Foldable (labels m x) (β (j+i))) :
    UniqueEnds (labels m x) (tests (labels m x) β i m) := by
  obtain ⟨d,t⟩ := h.composite p
  intro γ η g e r' q
  exact (t.same g).trans ((h.room.same (fun _ y => y.1) d t.away a
    g.1 e.1 r' q).trans (t.same e).symm)

public theorem late.tests (y : γ ∈ late M β) (m : ℕ) :
    ∀ᶠ i in atTop, γ ∈ Windows.tests M β i m := by
  obtain ⟨k,s⟩ := eventually_atTop.mp y.2
  filter_upwards [eventually_ge_atTop k] with i p
  exact ⟨y.1,fun j _ => s (j+i) (by omega)⟩

/-- It suffices to test any two proposed paths against a sufficiently
late window for that pair. No global uniform threshold is needed. -/
public theorem MarkedBlock.unique_late (h : MarkedBlock r b m n x ψ φ s G k P)
    (v : Rays m x P β) (a : InjOn (β 0) (Ici 0))
    (u : ∀ᶠ j in atTop, Foldable (labels m x) (β j)) :
    UniqueEnds (labels m x) (late (labels m x) β) := by
  intro γ η g e r' q
  obtain ⟨l,t⟩ := eventually_atTop.mp u
  have i := v.window a h.push h.cycle h.life
  obtain ⟨N,p,b',d,y⟩ := (i.and ((late.tests g m).and
    ((late.tests e m).and (eventually_ge_atTop l)))).exists
  exact p.unique h.cycle.labels_size.1 (fun j _ => t (j+N) (by omega)) b' d r' q

/-- Distance after five full returns, reducing uniqueness to a
construction local to one marked ray at a time. -/
public theorem MarkedBlock.steps_of_folds (h : MarkedBlock r b m n x ψ φ s G k P)
    (v : Rays m x P β) (g : InjOn (β 0) (Ici 0))
    (o : ∀ᶠ j in atTop, Foldable (labels m x) (β j))
    (y : Realized m x P X)
    (z : ∀ ⦃ξ⦄, ξ ∈ X → Skips (labels m x) (slit (β 0)) ξ)
    (d : a ∈ labels m x) (e : c ∈ labels m x) (ne : a ≠ c)
    (u : Steps (strand x P X (5*(m+1))) a l c) : 32 ≤ l :=
  h.thirty_two v (h.unique_late v g o) y z d e ne u

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
