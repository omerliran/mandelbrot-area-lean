module

public import MandelbrotArea.MarkedJoinStrand
public import MandelbrotArea.MarkedJoinShorten

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Collapse a run between older marks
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

/-- Concatenate actual paths upstairs, then project the whole path
by j steps. Every internal joining point then misses the primaries
and is carried to one after i further steps. -/
public theorem Steps.Run.collect
    (h : Steps.Run (strand x P (late (labels m x) β) (i+j))
      ((P ∘ quad x)^[j] ⁻¹' labels m x) a c) :
    (P ∘ quad x)^[i+j] c ∈ labels m x ∧
    ∃ γ : C(I,ℂ), γ 0 = a ∧ γ 1 = c ∧
      Sewn (extra m x P i) ((projectPath x P)^[i] ⁻¹' late (labels m x) β)
        ((projectPath x P)^[j] γ) := by
  induction h with
  | single e =>
    refine ⟨e.ends.2,?_⟩
    obtain ⟨_,γ,rfl,rfl,y⟩ := e
    rw [iterate_add_apply] at y
    exact ⟨γ,rfl,rfl,.single y⟩
  | @join a b c _ _ r l w =>
    obtain ⟨p,γ,u,v,d⟩ := l
    obtain ⟨k,η,f,g,e⟩ := w
    have q := v.trans f.symm
    refine ⟨k,splice γ η q,(splice_zero q).trans u,(splice_one q).trans g,?_⟩
    have s : ((projectPath x P)^[j] γ) 1 = ((projectPath x P)^[j] η) 0 := by
      rw [project_iterate,project_iterate,q]
    rw [project_splice x P j q s]
    refine .join d e s ?_
    rw [project_iterate,v]
    rw [iterate_add_apply] at p
    exact ⟨p,r⟩

/-- A run between two different older vertices gives one old edge.
No common sheet for the constituent paths is assumed. -/
public theorem Rays.compress (v : Rays m x P β) (w : Cycles m x P) (p : 0 < m)
    (d : (P ∘ quad x)^[j] a ∈ labels m x) (e : (P ∘ quad x)^[j] c ∈ labels m x)
    (ne : a ≠ c)
    (h : Steps.Run (strand x P (late (labels m x) β) (i+j))
      ((P ∘ quad x)^[j] ⁻¹' labels m x) a c) :
    strand x P (late (labels m x) β) j a c := by
  obtain ⟨γ,rfl,rfl,y⟩ := h.collect.2
  refine ⟨ne,γ,rfl,rfl,v.joins w p i y ?_ ?_⟩
  · rwa [project_iterate]
  · rwa [project_iterate]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
