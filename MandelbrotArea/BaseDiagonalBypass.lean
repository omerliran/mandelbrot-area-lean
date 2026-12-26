module

public import MandelbrotArea.BaseDiagonalConnect
public import MandelbrotArea.BaseDiagonalArc
public import MandelbrotArea.BaseDiagonalEndpoint

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Bypassing the intermediate mark with two avoidance witnesses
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
/-- Concatenate through a mark away from the closed test ray.
Trimming in the image of the same fold on both sides makes an
ordinary punctured-ball path sufficient for the missing connector. -/
public theorem DualArc.bypass (d : DualArc M (uncut M β i m) S a z)
    (e : DualArc M (uncut M β i m) S z c) (h : Swept M β i m D₁)
    (f : M.Finite) (u : a ∈ M) (v : c ∈ M) (k : z ∈ M) (o : Sᶜ ∈ 𝓝 z) :
    DualArc M (uncut M β i m) S a c := by
  obtain ⟨V,n,t⟩ := dual_connect f k h.away (h.fixed k) o
  obtain ⟨x,l,r,A⟩ := d.trim_end h u k o n
  obtain ⟨y,q,w,B⟩ := e.back.trim_end h v k o n
  have C := t l r q w
  have j := C.source_mem
  have b' := C.target_mem
  have path := DualArc.of_joined (M := M) (U := uncut M β i m) (fun _ a => a.1) C
  exact (A.splice path j.1 j.1.1 j.2).splice B.back b'.1 b'.1.1 b'.2

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
