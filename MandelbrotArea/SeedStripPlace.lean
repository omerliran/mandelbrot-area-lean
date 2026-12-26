module

public import MandelbrotArea.SeedStripShort
public import MandelbrotArea.SeedStripMove

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# A chart around a segment exposed to the exterior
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

/-- Turn a short open segment in the exterior into an entire
strip, keeping only the centerline away from the diagram. -/
public theorem place_strip (f : M.Finite) (g : M ⊆ K)
    (o : IsOpen U) (c : IsPreconnected U) (i : (0:ℂ) ∈ U)
    (d : Disjoint U (invertAt a₀ '' K)) (z' : z ∈ invertAt a₀ '' M)
    (p : ‖a‖ = 1) (q : ∀ᶠ t : ℝ in 𝓝[>] 0, z + a * (t:ℂ) ∈ U) :
    ∃ L T, Positioned M K a₀ L T := by
  obtain ⟨L,l,r,j,k⟩ := short_segment a₀ (f.image (invertAt a₀)) a z q
  obtain ⟨T,b',v,m⟩ := send_to_pole o c i p (j _ ⟨l,le_rfl⟩)
  have drop (y : ℂ) (w : T y ∈ invertAt a₀ '' K) : T y = z + a*y :=
    (m y).2 (fun u => disjoint_left.mp d u w)
  have start : T 0 = z := by
    have y : z ∉ U := fun e => disjoint_left.mp d e (image_mono g z')
    have e : T 0 ∉ U := by simpa [(m 0).1] using y
    simpa using (m 0).2 e
  refine ⟨L,T,l,r,?_,b',v,?_,?_⟩
  · rw [start]
    obtain ⟨b,hb,bz⟩ := z'
    rwa [← bz,undo_invert]
  · intro s e y
    have u : T s ∈ U := (m _).1.mpr (j _ ⟨e.1,e.2.le⟩)
    apply disjoint_left.mp d u
    exact ⟨_,y,by simp [seedMap,invert_undo]⟩
  rintro ⟨s,t⟩ n b e y
  let w : ℂ := (s:ℂ) + t*Complex.I
  have h : T w ∈ invertAt a₀ '' M := ⟨_,y,invert_undo _ _⟩
  have small : ‖w‖ < 2*L := by
    refine (norm_add_le _ _).trans_lt ?_
    simp only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one]
    rw [two_mul]
    exact add_lt_add b e
  have eq : T w = z := by
    apply k _ h
    rw [drop _ (image_mono g h),dist_eq_norm,add_sub_cancel_left,norm_mul,p,one_mul]
    exact small
  have zero := T.injective (eq.trans start.symm)
  exact n (Prod.ext (by simpa [w] using congrArg Complex.re zero)
    (by simpa [w] using congrArg Complex.im zero))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
