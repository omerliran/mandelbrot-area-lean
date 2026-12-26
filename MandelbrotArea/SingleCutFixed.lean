module

public import MandelbrotArea.SingleCutInject
public import MandelbrotArea.SingleCutPath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Uniqueness before filling all the extra inverse marks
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
/-- Once both high endpoints are prescribed and different, a concrete
projected path has only one lift between them. Intermediate visits to
zero by either of the two endpoints are allowed. -/
public theorem Rays.exact_path (v : Rays m x P β) (w : Cycles m x P) (p : 0 < m)
    (e : (projectPath x P)^[j] γ = (projectPath x P)^[j] η)
    (q : (projectPath x P)^[j] γ ∈ late (labels m x) β)
    (i : γ 0 = η 0) (l : γ 1 = η 1) (d : γ 0 ≠ γ 1) : γ = η := by
  induction j generalizing γ η with
  | zero => exact e
  | succ j ih =>
    have u := v.down w p (j := j) (a := γ 0) (c := γ 1) ⟨d,γ,rfl,rfl,q⟩
    have off (t : I) (a : t ≠ 0) (b : t ≠ 1) : γ t ≠ 0 := by
      intro h
      apply q.1.2.2.2.2 t a b
      rw [project_iterate,h]
      exact w.maps.iterate _ ⟨0,Nat.zero_le _,rfl⟩
    rw [iterate_succ_apply,iterate_succ_apply (projectPath x P) j η] at e
    rw [iterate_succ_apply] at q
    have t : projectPath x P γ = projectPath x P η :=
      ih e q (congrArg (P ∘ quad x) i) (congrArg (P ∘ quad x) l) u.1
    exact projectPath.inject t i l d off

/-- With distinct endpoints upstairs there is at most one marked class,
even before filling *any* additional inverse marks. -/
public theorem Rays.unique_above (v : Rays m x P β) (w : Cycles m x P) (p : 0 < m)
    (u : UniqueEnds (labels m x) (late (labels m x) β))
    (q : (projectPath x P)^[j] γ ∈ late (labels m x) β)
    (r : (projectPath x P)^[j] η ∈ late (labels m x) β)
    (i : γ 0 = η 0) (l : γ 1 = η 1) (d : γ 0 ≠ γ 1) :
    Same ((P ∘ quad x)^[j] ⁻¹' labels m x) γ η := by
  obtain ⟨ξ,h,t⟩ := w.lift_iterate p j (u q r
    (by rw [project_iterate,project_iterate,i]) (by rw [project_iterate,project_iterate,l]))
  have e := v.exact_path w p t (t.symm ▸ r) (h.zero.trans i) (h.one.trans l)
    (by rw [h.zero,h.one]; exact d)
  rwa [← e]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
