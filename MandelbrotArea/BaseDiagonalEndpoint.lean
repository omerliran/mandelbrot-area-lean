module

public import MandelbrotArea.BaseDiagonalFolded
public import MandelbrotArea.BaseDiagonalTrim
public import MandelbrotArea.BaseDiagonalNear

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Trimming at a point in the image of the fold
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
/-- The new endpoint of the trimmed arc is the image by the fold of
an unmarked point as close to the old endpoint as desired. -/
public theorem DualArc.trim_end (d : DualArc M (uncut M β i m) S a c)
    (h : Swept M β i m D₁) (u : a ∈ M) (p : c ∈ M)
    (j : Sᶜ ∈ 𝓝 c) (o : V ∈ 𝓝 c) :
    ∃ z ∈ V, z ∉ M ∧ DualArc M (uncut M β i m) S a (D₁ z) := by
  obtain ⟨γ,rfl,rfl,r,k⟩ := d
  obtain ⟨η,e,y⟩ := h.arc u p r k
  obtain ⟨H,t,f,g,l,b',n⟩ := e.square
  have a₁ (s : I) : H (s,0) = γ 0 := (l s).trans (h.fixed u)
  have c₁ (s : I) : H (s,1) = γ 1 := (b' s).trans (h.fixed p)
  have z : ∀ᶠ v in 𝓝[<] (1:I), γ v ∈ V :=
    (γ.continuous.continuousWithinAt (s := Iio (1:I)) (x := 1)) o
  obtain ⟨v,⟨q₀,q₁⟩,z',a'⟩ := near_end_exists _
    (near_end_open.and (z.and (all_close H t c₁ j)))
  refine ⟨γ v,z',(r v q₀ q₁).1,?_⟩
  rw [show D₁ (γ v) = H (0,v) from (f v).symm]
  exact front_dual H t a₁ (fun s t => n (s,t))
    (fun t l d => by rw [f]; exact h.away (r t l d).1)
    (fun t l d => by rw [g]; exact y t l d) q₀ q₁ a'

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
