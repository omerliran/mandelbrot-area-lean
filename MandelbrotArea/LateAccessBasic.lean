module

public import MandelbrotArea.FiniteExteriorChord
public import MandelbrotArea.FiniteExteriorRepresentative

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One coherent family of marked rays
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

/-- A ray with marked start and no subsequent marks. Only the
nonnegative part of its parametrization is used. -/
public structure FromMark (M : Set ℂ) (a : C(ℝ,ℂ)) : Prop where
  start : a 0 ∈ M
  avoid : ∀ t : ℝ, 0 < t → a t ∉ M

/-- A single coherent choice of primary lifts. -/
public structure Rays (m : ℕ) (x : ℂ) (P : ℂ ≃ₜ ℂ) (β : ℕ → C(ℝ,ℂ)) : Prop where
  marked : ∀ j, FromMark (labels m x) (β j)
  lift : ∀ j, ∀ t : ℝ, 0 ≤ t → P (quad x (β (j+1) t)) = β j t
  straight : ∀ᶠ t : ℝ in atTop, β 0 t = -(t:ℂ)

/-- Parameters where two ray prefixes meet, including their starts. -/
@[expose] public def meetings (a b : C(ℝ,ℂ)) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ a z.1 = b z.2}

public theorem Rays.project (h : Rays m x P β) (i j : ℕ) (q : 0 ≤ s) :
    (P ∘ quad x)^[j] (β (i+j) s) = β i s := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply,comp_apply,← Nat.add_assoc,h.lift _ _ q]; exact ih

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
