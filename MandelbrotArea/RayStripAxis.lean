module

public import MandelbrotArea.RayStripBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The central ray and ordinary points of a lifted chart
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

public theorem band_axis (u : s₁ ∈ Ioo 0 L) : (s₁,0) ∈ band L :=
  ⟨u,neg_lt_zero.mpr (u.1.trans u.2),u.1.trans u.2⟩

public theorem band_top (u : s₁ ∈ Ioo 0 L) : (s₁,s₁) ∈ band L :=
  ⟨u,(neg_lt_zero.mpr (u.1.trans u.2)).trans u.1,u.2⟩

public theorem RayChart.axes (h : RayChart M α L C₀) :
    slit α = (fun s => C₀ (s,0)) '' Ioo 0 L := by
  obtain ⟨θ,_,_,y,t⟩ := h.line
  rw [← y,image_image]
  exact image_congr (fun x p => (t x p).symm)

public theorem RayChart.slit_in (h : RayChart M α L C₀) :
    slit α ⊆ C₀ '' band L := by
  rw [h.axes]
  rintro _ ⟨s,u,rfl⟩
  exact ⟨_,band_axis u,rfl⟩

public theorem RayChart.off_zero (h : RayChart (labels m x) α L C₀)
    {y : ℝ × ℝ} (v : y ∈ band L) : C₀ y ≠ 0 := by
  intro e
  apply h.free v
  rw [e]
  exact ⟨0,Nat.zero_le _,rfl⟩

public theorem Rays.free_preimage (h : Rays m x P β) (i : ℕ) {z : ℂ}
    (e : (P ∘ quad x) z ∉ labels m x ∧ (P ∘ quad x) z ∉ slit (β i)) (w : Cycles m x P) :
    z ∉ labels m x ∧ z ∉ slit (β (i+1)) := by
  refine ⟨fun v => e.1 (w.maps v),?_⟩
  rintro ⟨t,p,rfl⟩
  exact e.2 ⟨t,p,(h.lift _ _ (show 0 < t from p).le).symm⟩

public theorem negate_project (x : ℂ) (P : ℂ ≃ₜ ℂ) (z : ℂ) :
    (P ∘ quad x) (-z) = (P ∘ quad x) z := by
  simp [quad]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
