module

public import MandelbrotArea.SingleCutEdge
public import MandelbrotArea.SingleCutAway
public import MandelbrotArea.SingleCutHull

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# A finite walk off zero separates every pair of opposite points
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
/-- For each finite walk a single late index serves every edge.
Each edge can have its own representative. -/
public theorem Rays.off_cut (v : Rays m x P β) (w : Cycles m x P) (p : 0 < m)
    (d : Away (webGraph m x P β (j+1)) 0 a c) :
    ∀ᶠ n in atTop, β (n+j) 0 = P x →
      a = c ∨ JoinedIn {z | (P ∘ quad x) z ∉ β (n+j) '' Ici 0} a c := by
  induction d with
  | refl => exact Eventually.of_forall fun _ _ => .inl rfl
  | next prev edge nz ih =>
    filter_upwards [ih,v.edge_cut w p edge prev.finish nz] with n before last eq
    refine .inr ?_
    rcases before eq with rfl|first
    · exact last eq
    exact first.trans (last eq)

/-- A walk off zero cannot join two different points of one fiber. -/
public theorem Rays.off_injective (v : Rays m x P β) (w : Cycles m x P) (p : 0 < m)
    (d : Away (webGraph m x P β (j+1)) 0 a c)
    (e : (P ∘ quad x) a = (P ∘ quad x) c) : a = c := by
  obtain ⟨N,k⟩ := eventually_atTop.mp (v.off_cut w p d)
  have h : P x ∈ labels m x := by
    rw [← (pushed_zero x P 0).mpr rfl]
    exact w.maps ⟨0,Nat.zero_le _,rfl⟩
  obtain ⟨l,_,q⟩ := v.all w (N+j) h
  rw [← Nat.add_assoc] at q
  exact (k (l+N) (Nat.le_add_left N l) q).elim id
    fun i => joined_on_cut (v.escape _) q i e

/-- Projecting a strand by one step preserves distinct endpoints. -/
public theorem Rays.down (v : Rays m x P β) (w : Cycles m x P) (p : 0 < m)
    (d : webGraph m x P β (j+1) a c) :
    webGraph m x P β j ((P ∘ quad x) a) ((P ∘ quad x) c) := by
  have ne : (P ∘ quad x) a ≠ (P ∘ quad x) c := by
    intro e
    apply d.1
    have z : a = 0 ↔ c = 0 := by rw [← pushed_zero x P a,← pushed_zero x P c,e]
    by_cases y : a = 0
    · exact y.trans (z.mp y).symm
    exact v.off_injective w p ((Away.refl y).next d (mt z.mpr y)) e
  obtain ⟨_,γ,rfl,rfl,y⟩ := d
  refine ⟨ne,projectPath x P γ,rfl,rfl,?_⟩
  rwa [iterate_succ_apply] at y

public theorem Rays.different (v : Rays m x P β) (w : Cycles m x P) (p : 0 < m)
    (d : webGraph m x P β j a c) :
    (P ∘ quad x)^[j] a ≠ (P ∘ quad x)^[j] c := by
  induction j generalizing a c with
  | zero => exact d.1
  | succ j ih =>
    rw [iterate_succ_apply,iterate_succ_apply]
    exact ih (v.down w p d)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
