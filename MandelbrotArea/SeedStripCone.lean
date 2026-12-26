module

public import MandelbrotArea.SeedStripRadial

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Radial contraction in the exterior component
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

/-- A connected subset of the complement which meets the component
of zero is contained in the same component. -/
public theorem stay_exterior (i : (0:ℂ) ∉ K) (p : IsPreconnected V) (v : V ⊆ Kᶜ)
    (x : a ∈ V) (y : a ∈ connectedComponentIn Kᶜ (0:ℂ)) :
    V ⊆ connectedComponentIn Kᶜ (0:ℂ) := by
  let U := connectedComponentIn Kᶜ (0:ℂ)
  have e : IsPreconnected (U ∪ V) :=
    IsPreconnected.union a y x isPreconnected_connectedComponentIn p
  have d : (0:ℂ) ∈ U := mem_connectedComponentIn i
  exact subset_union_right.trans
    (e.subset_connectedComponentIn (Or.inl d) (union_subset (connectedComponentIn_subset _ _) v))

/-- Contracting a coordinate point on its radius preserves its
component, even when the missing set has many other components. -/
public theorem stay_radius (i : (0:ℂ) ∉ K) (c : ContinuousOn g (ball 0 δ))
    (j : ∀ y ∈ ball (0:ℂ) δ, g y ∉ K →
      ∀ t : ℝ, t ∈ Ioc 0 1 → g ((t:ℂ) * y) ∉ K)
    (l : x ∈ ball (0:ℂ) δ) (v : g x ∈ connectedComponentIn Kᶜ (0:ℂ))
    (q : s ∈ Ioc (0:ℝ) 1) : g ((s:ℂ)*x) ∈ connectedComponentIn Kᶜ (0:ℂ) := by
  let F (t : ℝ) := (t:ℂ)*x
  have u : Continuous F := Complex.continuous_ofReal.mul continuous_const
  have b : MapsTo F (Ioc (0:ℝ) 1) (ball (0:ℂ) δ) := by
    intro t p
    rw [mem_ball_zero_iff]
    simp only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) p.2).trans_lt (mem_ball_zero_iff.mp l)
  have h := isPreconnected_Ioc.image (g ∘ F) (c.comp u.continuousOn b)
  exact stay_exterior i h
    (image_subset_iff.mpr (fun _ r => j _ l (connectedComponentIn_subset _ _ v) _ r))
    ⟨1,⟨zero_lt_one,le_rfl⟩,by simp [F]⟩ v (mem_image_of_mem _ q)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
