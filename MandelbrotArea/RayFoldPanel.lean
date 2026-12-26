module

public import MandelbrotArea.RayFoldPosition
public import MandelbrotArea.RayFoldProper

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# A narrowed strip is proper with one collapsed end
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

public theorem Taper.panel (h : Taper C₀ L O w) (c : RayChart M α L C₀)
    (m : FromMark M α) (u : α 0 ∈ O) : Panel M (slit α) O L (C₀ ∘ rowPos w) := by
  refine ⟨h.proper c,?_,?_,?_,?_,h.mark c m,?_,h.middle c m⟩
  · rw [image_comp]
    refine c.region _ ?_ h.coord_open
    rintro _ ⟨z,y,rfl⟩
    exact h.inside_band z y.1
  · intro z
    rcases z.1.property.1.eq_or_lt with e|p
    · rw [comp_apply,h.tip e.symm,c.start]
      exact u
    exact h.inside _ ⟨p,z.1.property.2⟩ _ (h.bound z)
  · intro z y e
    have q := (h.mark c m z).symm.trans
      ((iff_of_eq (congrArg (fun a => a ∈ M) e)).trans (h.mark c m y))
    rcases z.1.property.1.eq_or_lt with a|a
    · exact Or.inr ⟨a.symm,q.mp a.symm⟩
    have b' := lt_of_le_of_ne y.1.property.1 (fun t => a.ne' (q.mpr t.symm))
    exact Or.inl (h.index a (c.inj (h.inside_band z a) (h.inside_band y b') e))
  · intro z p t
    simp only [comp_apply,h.tip p,h.tip (z := (z.1,t)) p]
  · rw [c.axes]
    rintro _ ⟨s,y,rfl⟩
    let m₀ : I := ⟨1/2,by norm_num,by norm_num⟩
    refine ⟨(⟨s,y.1.le,y.2⟩,m₀),?_⟩
    simp [rowPos,m₀]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
