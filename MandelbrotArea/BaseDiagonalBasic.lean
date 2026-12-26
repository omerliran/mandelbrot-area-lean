module

public import MandelbrotArea.SingleCutDown

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Two representatives for a marked diagonal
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
  {a₀ : ℝ} {T₀ : ℂ ≃ₜ ℂ}
/-- Two possibly different representatives of one class. The open
part of the first stays in U. The second misses S at interior times.
The endpoints need not be marked. -/
@[expose] public def DualArc (M U S : Set ℂ) (a c : ℂ) : Prop :=
  ∃ γ : C(I,ℂ), γ 0 = a ∧ γ 1 = c ∧
    (∀ t, t ≠ 0 → t ≠ 1 → γ t ∈ U) ∧ Skips M S γ

/-- Restrict a path to the initial interval ending at v. -/
@[expose] public def frontCut (γ : C(I,ℂ)) (v : I) : C(I,ℂ) :=
  ⟨fun t => γ (v*t),γ.continuous.comp (continuous_const.mul continuous_id)⟩

public theorem frontCut_start : frontCut γ v 0 = γ 0 := by simp [frontCut]

public theorem frontCut_end : frontCut γ v 1 = γ v := by simp [frontCut]

public theorem frontCut_inner (p : v ≠ 0) (q : v ≠ 1) (h : t ≠ 0) :
    v*t ≠ 0 ∧ v*t ≠ 1 := by
  have a : 0 < v.val := lt_of_le_of_ne v.2.1 (fun y => p (Subtype.ext y.symm))
  have b : v.val < 1 := lt_of_le_of_ne v.2.2 (fun y => q (Subtype.ext y))
  have d : 0 < t.val := lt_of_le_of_ne t.2.1 (fun y => h (Subtype.ext y.symm))
  exact ⟨fun y => (mul_pos a d).ne' (congrArg Subtype.val y),
    fun y => (lt_of_le_of_lt (mul_le_of_le_one_right a.le t.2.2) b).ne (congrArg Subtype.val y)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
