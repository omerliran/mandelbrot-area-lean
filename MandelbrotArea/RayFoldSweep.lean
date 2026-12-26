module

public import MandelbrotArea.RayFoldGlobal
public import MandelbrotArea.RayFoldTrace

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# A local deformation supported near the closed ray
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
  {α : C(ℝ,ℂ)} {D₁ D₂ : C(ℂ,ℂ)} {A₀ A₁ : I × I → ℂ} {v : I} {w : ℝ → ℝ}
  {C₀ C₁ : ℝ × ℝ → ℂ} {ε : ℝ} {B₀ B₁ : C(Icc (0:ℝ) ε, C(I,ℂ))}
  {O : Set ℂ}
  {R R' : Row L → ℂ}

/-- The folded map and the tracks through its two sides descend
to the plane, even at the collapsed initial transverse interval. -/
public theorem Panel.sweep (h : Panel M S O L R) (k : Reroute M S O L R R') :
    ∃ d : C(ℂ,ℂ), Sweeps M S O d := by
  obtain ⟨d,u,a⟩ := h.global k
  have y (z) (p : z ∉ M) : d z ∉ M ∧ d z ∉ S := by
    by_cases q : z ∈ range R
    · obtain ⟨x,rfl⟩ := q
      rw [u]
      apply k.free
      exact lt_of_le_of_ne x.1.property.1 (fun e => p ((h.marks _).mpr e.symm))
    rw [a _ q]
    exact ⟨p,fun e => q (h.hits e)⟩
  refine ⟨d,?_,fun _ v => (y _ v).1,fun _ v => (y _ v).2,?_,?_,h.trace k d u a⟩
  · intro z p
    by_cases q : z ∈ range R
    · obtain ⟨x,rfl⟩ := q
      exact (u x).trans (k.fixed x (fun v => v.1.ne' ((h.marks _).mp p)))
    exact a _ q
  · intro z p
    by_cases q : z ∈ range R
    · obtain ⟨x,rfl⟩ := q
      rw [u]
      exact k.inside x
    rwa [a _ q]
  · intro z p
    apply a
    rintro ⟨x,rfl⟩
    exact p (h.inside x)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
