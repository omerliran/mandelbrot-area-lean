module

public import MandelbrotArea.RayFoldCoords

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Marks and the central ray in the narrowed coordinates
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

public theorem Taper.tip (h : Taper C₀ L O w) {z : Row L} (q : z.1.val = 0) :
    rowPos w z = (0,0) := by simp [rowPos,q,h.zero]

public theorem Taper.index (h : Taper C₀ L O w) {z y : Row L}
    (p : 0 < z.1.val) (e : rowPos w z = rowPos w y) : z = y := by
  have k : 0 < w z.1.val := h.pos _ ⟨p,z.1.property.2⟩
  have f : z.1.val = y.1.val := congrArg Prod.fst e
  have d := congrArg Prod.snd e
  simp only [rowPos,← f] at d
  have t := mul_right_cancel₀ k.ne' d
  exact Prod.ext (Subtype.ext f) (Subtype.ext (by linarith only [t]))

public theorem Taper.mark (h : Taper C₀ L O w) (c : RayChart M α L C₀) (v : FromMark M α)
    (z : Row L) : C₀ (rowPos w z) ∈ M ↔ z.1.val = 0 := by
  rcases z.1.property.1.eq_or_lt with e|p
  · rw [h.tip e.symm,c.start]
    exact iff_of_true v.start e.symm
  exact iff_of_false (c.free (h.inside_band z p)) p.ne'

public theorem Taper.middle (h : Taper C₀ L O w) (c : RayChart M α L C₀) (v : FromMark M α)
    (z : Row L) : C₀ (rowPos w z) ∈ slit α ↔ 0 < z.1.val ∧ z.2.val = 1/2 := by
  constructor
  · intro y
    have p : 0 < z.1.val := lt_of_le_of_ne z.1.property.1
      (fun t => disjoint_left.mp v.free ((h.mark c v z).mpr t.symm) y)
    rw [c.axes] at y
    obtain ⟨s,l,b⟩ := y
    have d := congrArg Prod.snd (c.inj (h.inside_band z p) (band_axis l) b.symm)
    change (2*z.2.val-1)*w z.1.val = 0 at d
    have m := (mul_eq_zero.mp d).resolve_right (h.pos _ ⟨p,z.1.property.2⟩).ne'
    exact ⟨p,by linarith only [m]⟩
  rintro ⟨p,t⟩
  rw [c.axes]
  refine ⟨_,⟨p,z.1.property.2⟩,?_⟩
  simp [rowPos,t]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
