module

public import MandelbrotArea.MarkedJoinWitness
public import MandelbrotArea.MarkedJoinSkips

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite joins preserve eventual avoidance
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

/-- Replace every segment against the same fixed test ray and join the
new representatives at exactly the same additional inverse marks. -/
public theorem Rays.join_at (h : Rays m x P β) (w : Cycles m x P) (p : 0 < m)
    (i j : ℕ) (e : Sewn (extra m x P j) ((projectPath x P)^[j] ⁻¹' X) γ)
    (v : ∀ ⦃ξ⦄, ξ ∈ X → Skips (labels m x) (slit (β i)) ξ) :
    Skips (labels m x) (slit (β (i+j))) γ := by
  induction e with
  | single y => exact h.pull w p i j (v y)
  | join _ _ q u f g => exact f.splice g q u.2 (h.no_extra i j u)

/-- Membership in the stable realization family gives an avoidance
witness against every ray of the sequence, starting with the given
seed. Different rays may use different witnesses. -/
public theorem Rays.stable (h : Rays m x P β) (w : Cycles m x P) (p : 0 < m)
    (a : Realized m x P X)
    (v : ∀ ⦃ξ⦄, ξ ∈ X → Skips (labels m x) (slit (β 0)) ξ) (i : ℕ) :
    ∀ ⦃ξ⦄, ξ ∈ X → Skips (labels m x) (slit (β i)) ξ := by
  induction i with
  | zero => exact v
  | succ i ih =>
    intro γ y
    obtain ⟨_,η,t,q⟩ := a y
    exact (h.join_at w p i 1 q ih).change t

public theorem Rays.includes (h : Rays m x P β) (w : Cycles m x P) (p : 0 < m)
    (a : Realized m x P X)
    (v : ∀ ⦃ξ⦄, ξ ∈ X → Skips (labels m x) (slit (β 0)) ξ) :
    X ⊆ late (labels m x) β :=
  fun _ y => ⟨(a y).1,Eventually.of_forall (fun i => h.stable w p a v i y)⟩

/-- A finite assembly of lifts of late classes again has late
avoidance. Only the two outer endpoints need to be primary. -/
public theorem Rays.joins (h : Rays m x P β) (w : Cycles m x P) (p : 0 < m) (j : ℕ)
    (e : Sewn (extra m x P j) ((projectPath x P)^[j] ⁻¹' late (labels m x) β) γ)
    (a : γ 0 ∈ labels m x) (b' : γ 1 ∈ labels m x) : γ ∈ late (labels m x) β := by
  have skips : ∀ᶠ i in atTop, Skips (labels m x) (slit (β (i+j))) γ := by
    clear a b'
    induction e with
    | @single γ y =>
      have q : (projectPath x P)^[j] γ ∈ late (labels m x) β := y
      exact q.2.mono (fun i l => h.pull w p i j l)
    | join _ _ q u f g =>
      filter_upwards [f,g] with i l r
      exact l.splice r q u.2 (h.no_extra i j u)
  obtain ⟨i,v⟩ := eventually_atTop.mp skips
  obtain ⟨_,t,_⟩ := v i le_rfl
  refine ⟨⟨a,b',t.left⟩,eventually_atTop.mpr ⟨i+j,?_⟩⟩
  intro y k
  have d := v (y-j) (by omega)
  rwa [Nat.sub_add_cancel (by omega : j ≤ y)] at d

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
