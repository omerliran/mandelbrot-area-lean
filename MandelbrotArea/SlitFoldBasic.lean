module

public import MandelbrotArea.MarkedJoinDoubling
public import MandelbrotArea.MarkedJoinSize

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local deformations off the marked rays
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

/-- The part of the marked plane left after removing a window of rays. -/
@[expose] public def uncut (M : Set ℂ) (β : ℕ → C(ℝ,ℂ)) (i m : ℕ) : Set ℂ :=
  {z | z ∉ M ∧ ∀ j ≤ m, z ∉ slit (β (j+i))}

/-- Remove a single open slit while preserving all other disjoint
slits. The homotopy is only defined off the removed slit. -/
public structure Sweeps (M S O : Set ℂ) (D : C(ℂ,ℂ)) : Prop where
  fix : EqOn D id M
  keep : MapsTo D Mᶜ Mᶜ
  clear : MapsTo D Mᶜ Sᶜ
  stay : MapsTo D O O
  away : EqOn D id Oᶜ
  move : ∃ H : I × ℂ → ℂ, ContinuousOn H (univ ×ˢ Sᶜ) ∧
    (∀ z ∉ S, H (0,z) = z) ∧ (∀ z ∉ S, H (1,z) = D z) ∧
    (∀ t z, z ∈ M → H (t,z) = z) ∧
    (∀ t z, z ∉ M → z ∉ S → H (t,z) ∉ M ∧ H (t,z) ∉ S) ∧
    (∀ t z, z ∈ O → z ∉ S → H (t,z) ∈ O) ∧
    (∀ t z, z ∉ O → H (t,z) = z)

/-- For a continuously varying pair of initial tails, only the
short portion up to v will be used. -/
public structure InitialBridge (M : Set ℂ) (γ η : C(I,ℂ)) (v : I)
    (A₀ : I × I → ℂ) : Prop where
  cont : ContinuousOn A₀ (univ ×ˢ Iic v)
  zero : ∀ t ≤ v, A₀ (0,t) = γ t
  one : ∀ t ≤ v, A₀ (1,t) = η t
  endpt : ∀ t, A₀ (t,0) = γ 0
  avoid : ∀ s t, t ≠ 0 → t ≤ v → A₀ (s,t) ∉ M

/-- Four sides of the remaining central rectangle. -/
@[expose] public def trimRim (v w : I) : Set (I × I) :=
  ({0,1} ×ˢ Icc v w) ∪ (univ ×ˢ {v,w})

/-- Every compact connected subset has a common chart inside U. -/
@[expose] public def ChartRoom (U : Set ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K → IsConnected K → ∃ V ⊆ U, K ⊆ V ∧ ∃ f, DiskMap f V

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
