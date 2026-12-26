module

public import MandelbrotArea.MarkedJoinCollect

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Each full return doubles the minimum walk length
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

/-- Drop a whole period of inverse images. For walks between old
vertices the number of steps can be at least halved. -/
public theorem MarkedBlock.shorten (h : MarkedBlock r b m n x ψ φ s G k P)
    (v : Rays m x P β) (w : UniqueEnds (labels m x) (late (labels m x) β))
    (j : ℕ) (d : (P ∘ quad x)^[j] a ∈ labels m x)
    (e : (P ∘ quad x)^[j] c ∈ labels m x)
    (u : Steps (strand x P (late (labels m x) β) (m+1+j)) a l c) :
    ∃ i, 2*i ≤ l ∧ Steps (strand x P (late (labels m x) β) j) a i c :=
  u.shorten (O := (P ∘ quad x)^[j] ⁻¹' labels m x) d e
    (fun _ _ d e => h.no_strand v w j d e)
    (fun _ _ d e ne y => v.compress h.cycle h.pos d e ne y)

/-- A walk between distinct primary marks needs at least twice as
many edges for each full period pulled back. -/
public theorem MarkedBlock.doubling (h : MarkedBlock r b m n x ψ φ s G k P)
    (v : Rays m x P β) (w : UniqueEnds (labels m x) (late (labels m x) β))
    (d : a ∈ labels m x) (e : c ∈ labels m x) (ne : a ≠ c)
    (j : ℕ) (u : Steps (strand x P (late (labels m x) β) (j*(m+1))) a l c) :
    2^j ≤ l := by
  induction j generalizing l with
  | zero =>
    rw [pow_zero]
    cases u with
    | refl => exact (ne rfl).elim
    | next => exact Nat.succ_pos _
  | succ j ih =>
    rw [Nat.succ_mul,add_comm] at u
    obtain ⟨i,q,y⟩ := h.shorten v w (j*(m+1))
      (h.cycle.maps.iterate _ d) (h.cycle.maps.iterate _ e) u
    rw [pow_succ,mul_comm]
    exact (Nat.mul_le_mul_left 2 (ih y)).trans q

/-- Five full returns force at least 32 segments in every walk of
a realized family avoiding the seed. -/
public theorem MarkedBlock.thirty_two (h : MarkedBlock r b m n x ψ φ s G k P)
    (v : Rays m x P β) (w : UniqueEnds (labels m x) (late (labels m x) β))
    (y : Realized m x P X)
    (z : ∀ ⦃ξ⦄, ξ ∈ X → Skips (labels m x) (slit (β 0)) ξ)
    (d : a ∈ labels m x) (e : c ∈ labels m x) (ne : a ≠ c)
    (u : Steps (strand x P X (5*(m+1))) a l c) : 32 ≤ l := by
  apply h.doubling v w d e ne 5
  clear ne e d
  induction u with
  | refl => exact .refl
  | next _ edge ih =>
    obtain ⟨q,γ,i,j,mem⟩ := edge
    exact ih.next ⟨q,γ,i,j,v.includes h.cycle h.pos y z mem⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
