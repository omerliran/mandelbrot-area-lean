module

public import MandelbrotArea.RayStripOpposite
public import MandelbrotArea.RayStripSign

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The endpoint sign is constant across positive radii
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

/-- The short lift ends consistently on one of the two sides
specified by the two square roots, all the way down to radius zero. -/
public theorem RayChart.side (h : RayChart (labels m x) α L C₀)
    (p : 0 < ε) (q : ε < L)
    (e : ∀ r, (P ∘ quad x) (B₀ r 1) = (P ∘ quad x) (C₀ (r.val,r.val))) :
    (∀ r, B₀ r 1 = C₀ (r.val,r.val)) ∨
    (∀ r, B₀ r 1 = -C₀ (r.val,r.val)) := by
  let f (r : Icc (0:ℝ) ε) := B₀ r 1
  let g (r : Icc (0:ℝ) ε) := C₀ (r.val,r.val)
  have cf : Continuous f := continuous_eval.comp (B₀.continuous.prodMk continuous_const)
  have cg : Continuous g := h.cont.comp_continuous
    (continuous_subtype_val.prodMk continuous_subtype_val) (fun _ => band_upper q)
  let S := {r : Icc (0:ℝ) ε | 0 < r.val}
  have c : IsPreconnected S := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have s : Subtype.val '' S = Ioc (0:ℝ) ε := by
      ext r
      constructor
      · rintro ⟨r,t,rfl⟩
        exact ⟨t,r.property.2⟩
      exact fun y => ⟨⟨r,y.1.le,y.2⟩,y.1,rfl⟩
    rw [s]
    exact isPreconnected_Ioc
  have ne (r : Icc (0:ℝ) ε) (y : r ∈ S) : g r ≠ 0 :=
    h.off_zero (band_top ⟨y,r.property.2.trans_lt q⟩)
  rcases pushed_sign c cf.continuousOn cg.continuousOn (fun r _ => e r) ne with t|t
  · exact Or.inl (congrFun (close_radius p cf cg (fun _ y => t y)))
  exact Or.inr (congrFun (close_radius p cf cg.neg (fun _ y => t y)))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
