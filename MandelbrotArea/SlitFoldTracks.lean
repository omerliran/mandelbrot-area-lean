module

public import MandelbrotArea.SlitFoldBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deformations on the complement with the marked ends included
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

/-- A deformation on U together with its marked ends. There is
no requirement of a continuous deformation on the open slits. -/
@[expose] public def Tracks (M U : Set ℂ) (d : C(ℂ,ℂ)) : Prop :=
  ∃ H : I × ℂ → ℂ, ContinuousOn H (univ ×ˢ (M ∪ U)) ∧
    (∀ z ∈ M ∪ U, H (0,z) = z) ∧ (∀ z ∈ M ∪ U, H (1,z) = d z) ∧
    (∀ t z, z ∈ M → H (t,z) = z) ∧ ∀ t z, z ∈ U → H (t,z) ∈ U

public theorem Tracks.idle (M U : Set ℂ) : Tracks M U (ContinuousMap.id ℂ) :=
  ⟨Prod.snd,continuous_snd.continuousOn,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ _ => rfl,fun _ _ y => y⟩

public theorem Tracks.combine (h : Tracks M U D₁) (k : Tracks M U D₂) :
    Tracks M U (D₂.comp D₁) := by
  obtain ⟨H,c,a,b',u,z⟩ := h
  obtain ⟨L,d,f,g,v,p⟩ := k
  have e (s : I) (x : ℂ) (q : x ∈ M ∪ U) : H (s,x) ∈ M ∪ U := by
    rcases q with y|y
    · rw [u s x y]
      exact Or.inl y
    exact Or.inr (z s x y)
  let A (t : I × ℂ) := (t.1,H t)
  have m : MapsTo A (univ ×ˢ (M ∪ U)) (univ ×ˢ (M ∪ U)) :=
    fun x q => ⟨mem_univ _,e _ _ q.2⟩
  refine ⟨L ∘ A,d.comp (continuous_fst.continuousOn.prodMk c) m,?_,?_,?_,?_⟩
  · intro x q
    exact (f _ (e 0 _ q)).trans (a _ q)
  · intro x q
    exact (g _ (e 1 _ q)).trans (congrArg D₂ (b' x q))
  · intro t x q
    simp only [comp_apply,A,u t x q,v t x q]
  exact fun s x q => p s _ (z s _ q)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
