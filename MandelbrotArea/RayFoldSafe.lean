module

public import MandelbrotArea.RayFoldBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Pointwise requirements for a replacement path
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

/-- All the points used to reroute a row stay in O. The first
row is stationary. Every later one avoids both marks and slit. -/
@[expose] public def SafeRow (M S O : Set ℂ) (R : Row L → ℂ)
    (s : Ico (0:ℝ) L) (x : ℂ) : Prop :=
  x ∈ O ∧ (s.val = 0 → x = R (s,0)) ∧ (0 < s.val → x ∉ M ∧ x ∉ S)

public theorem Panel.side (h : Panel M S O L R) {r s : Ico (0:ℝ) L}
    (e : r.val = 0 ↔ s.val = 0) (t : I) (l : t.val ≠ 1/2) :
    SafeRow M S O R s (R (r,t)) := by
  refine ⟨h.inside _,?_,?_⟩
  · intro a
    have d : r = s := Subtype.ext ((e.mpr a).trans a.symm)
    subst r
    exact (h.tip (s,t) a 0).symm
  intro a
  exact ⟨fun v => a.ne' (e.mp ((h.marks _).mp v)),fun v => l ((h.middle _).mp v).2⟩

/-- Stop moving toward the endpoint when the local detour is
available. At the collapsed end this is still radius zero. -/
@[expose] public def stopAt (p : 0 < δ) (s : Ico (0:ℝ) L) : Ico (0:ℝ) L :=
  ⟨min s.val δ,le_min s.property.1 p.le,(min_le_left _ _).trans_lt s.property.2⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
