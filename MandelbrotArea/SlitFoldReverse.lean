module

public import MandelbrotArea.SlitFoldBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reverse the initial bridge for the second endpoint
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

/-- Final tails, with the original orientation of the two paths. -/
public structure FinalBridge (M : Set ℂ) (γ η : C(I,ℂ)) (w : I)
    (A₁ : I × I → ℂ) : Prop where
  cont : ContinuousOn A₁ (univ ×ˢ Ici w)
  zero : ∀ t ≥ w, A₁ (0,t) = γ t
  one : ∀ t ≥ w, A₁ (1,t) = η t
  endpt : ∀ t, A₁ (t,1) = γ 1
  avoid : ∀ s t, t ≠ 1 → w ≤ t → A₁ (s,t) ∉ M

/-- Reverse the second variable of a marked path. -/
@[expose] public def reverseMarks (γ : C(I,ℂ)) : C(I,ℂ) :=
  ⟨γ ∘ unitInterval.symm,γ.continuous.comp unitInterval.continuous_symm⟩

public theorem Horizontal.back (a : Horizontal M γ) : Horizontal M (reverseMarks γ) := by
  have z : reverseMarks γ 0 = γ 1 := by simp [reverseMarks]
  have o : reverseMarks γ 1 = γ 0 := by simp [reverseMarks]
  refine ⟨z.symm ▸ a.2.1,o.symm ▸ a.1,rfl,rfl,?_⟩
  intro t p q
  apply a.2.2.2.2 (unitInterval.symm t)
  · intro e
    apply q
    simpa using congrArg unitInterval.symm e
  · intro e
    apply p
    simpa using congrArg unitInterval.symm e

public theorem InitialBridge.turn
    (b' : InitialBridge M (reverseMarks γ) (reverseMarks η) v A₀) :
    FinalBridge M γ η (unitInterval.symm v)
      (fun z => A₀ (z.1,unitInterval.symm z.2)) := by
  have tr (t : I) (p : unitInterval.symm v ≤ t) : unitInterval.symm t ≤ v := by
    change 1 - v.val ≤ t.val at p
    change 1 - t.val ≤ v.val
    linarith
  refine ⟨b'.cont.comp (continuous_fst.prodMk
    (unitInterval.continuous_symm.comp continuous_snd)).continuousOn
      (fun z y => ⟨mem_univ _,tr _ y.2⟩),?_,?_,?_,?_⟩
  · intro t p
    simpa [reverseMarks] using b'.zero _ (tr t p)
  · intro t p
    simpa [reverseMarks] using b'.one _ (tr t p)
  · intro t
    simpa [reverseMarks] using b'.endpt t
  · intro s t q p
    refine b'.avoid s _ ?_ (tr t p)
    intro e
    apply q
    simpa using congrArg unitInterval.symm e

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
