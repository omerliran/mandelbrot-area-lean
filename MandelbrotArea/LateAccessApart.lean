module

public import MandelbrotArea.LateAccessNear
public import MandelbrotArea.LateAccessUniform
public import MandelbrotArea.LateAccessCompact
public import MandelbrotArea.LateAccessLabels
public import MandelbrotArea.LateAccessProject

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Late access rays with different labels cannot meet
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

public lemma closed_labels (m : ℕ) (x : ℂ) : IsClosed (labels m x) :=
  ((finite_Iic m).image (fun i => (quad x)^[i] 0)).isClosed

public theorem Rays.meet_down (h : Rays m x P β) (i d : ℕ) :
    meetings (β i) (β (d+i)) ⊆ meetings (β 0) (β d) := by
  rintro z ⟨v,w,e⟩
  have a := h.project 0 i v
  rw [Nat.zero_add,e,h.project d i w] at a
  exact ⟨v,w,a.symm⟩

/-- A meeting of two late rays would lift one of a compact family
of crossings at the seed. The joined path has distinct endpoints, so
the uniform lifetime bound rules out all such meetings at once. -/
public theorem Rays.apart (h : Rays m x P β)
    (a : Push m x D P) (w : Cycles m x P) (e : Expires m x P)
    (p : 0 < d) (q : d ≤ m) :
    ∀ᶠ i in atTop, meetings (β i) (β (d+i)) = ∅ := by
  have pos := fun {z} (t : z ∈ meetings (β 0) (β d)) => h.positive w p q t
  have v (z) (t : z ∈ meetings (β 0) (β d)) :
      Horizontal (labels m x) (cross (β 0) (β d) z) :=
    cross_marked (h.marked _) (h.marked _) t.2.2 (pos t).1 (pos t).2
  have l := Expires.uniform e (h.compact a p) v (fun _ t =>
    cross_near (closed_labels _ _) (h.marked _) (h.marked _) t.2.2 (pos t).1 (pos t).2)
  filter_upwards [l] with i bound
  apply eq_empty_of_forall_notMem
  intro z g
  have b' := h.meet_down i d g
  have u : cross (β i) (β (d+i)) z 0 ∈ labels m x := by
    rw [cross_zero]; exact (h.marked _).start
  have r' : cross (β i) (β (d+i)) z 1 ∈ labels m x := by
    rw [cross_one]; exact (h.marked _).start
  have t := w.raw (v z b') u r' (h.project_cross i d g)
  have bad := (bound z b' t).equal
  rw [cross_zero,cross_one] at bad
  exact h.distinct w i p q bad

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
