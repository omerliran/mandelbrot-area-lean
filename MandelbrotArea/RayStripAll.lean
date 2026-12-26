module

public import MandelbrotArea.RayStripFamily

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pointwise properties of spliced paths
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

/-- A pointwise condition on both paths holds everywhere on their
splice, including the outer endpoints and join. -/
public theorem splice_all {R : ℂ → Prop} (q : γ 1 = η 0)
    (v : ∀ t, R (γ t)) (w : ∀ t, R (η t)) (t : I) :
    R (splice γ η q t) := by
  by_cases a : t = 0
  · rw [a,splice_zero]
    exact v _
  by_cases b : t = 1
  · rw [b,splice_one]
    exact w _
  by_contra l
  exact splice_avoids (M := {z | ¬R z}) (fun u _ _ y => y (v u))
    (fun u _ _ y => y (w u)) q (fun y => y (v 1)) t a b l

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
