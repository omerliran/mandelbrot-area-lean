module

public import MandelbrotArea.RayFoldPanel
public import MandelbrotArea.RayFoldCutoff
public import MandelbrotArea.RayFoldConnect
public import MandelbrotArea.RayFoldSweep
public import MandelbrotArea.RayFoldTaper

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# A single strip suffices for endpoint uniqueness and doubling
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

/-- An open strip with a local bypass allows removal of the slit
inside every prescribed neighborhood of the closed ray. -/
public theorem Ribbon.foldable (h : Ribbon M α) : Foldable M α := by
  intro O o a
  obtain ⟨m,L,C₀,v,ε,p,q,B,b⟩ := h
  obtain ⟨w,t⟩ := v.taper o a
  have y : α 0 ∈ O := a ⟨0,le_rfl,rfl⟩
  have u := t.panel v m y
  obtain ⟨δ,s,d,W,l,r',f⟩ := t.local_paths v b p q o y
  obtain ⟨F,j,k,g⟩ := u.connect s d W l r' f
  apply u.sweep (R' := fun z => F z.1 z.2)
  refine ⟨continuous_eval.comp ((F.continuous.comp continuous_fst).prodMk continuous_snd),
    fun z => (g z.1 z.2).1,?_,fun z => (g z.1 z.2).2.2⟩
  rintro ⟨r,i⟩ e
  rcases r.property.1.eq_or_lt with x|x
  · exact ((g r i).2.1 x.symm).trans (u.tip (r,i) x.symm 0)
  rcases eq_or_ne i 0 with z|z
  · subst i
    exact j r
  rcases eq_or_ne i 1 with z'|z'
  · subst i
    exact k r
  exact False.elim (e ⟨x,z,z'⟩)

/-- Uniqueness needs a strip only for the original ray. -/
public theorem MarkedBlock.unique_of_ribbon (h : MarkedBlock r b m n x ψ φ s G k P)
    (v : Rays m x P β) (g : InjOn (β 0) (Ici 0))
    (o : Ribbon (labels m x) (β 0)) :
    UniqueEnds (labels m x) (late (labels m x) β) :=
  h.unique_late v g (Eventually.of_forall (fun j => (v.ribbon h.cycle h.pos o j).foldable))

/-- A single seed with a strip, avoiding the realized family, now
suffices for the full distance estimate. -/
public theorem MarkedBlock.steps_of_ribbon (h : MarkedBlock r b m n x ψ φ s G k P)
    (v : Rays m x P β) (g : InjOn (β 0) (Ici 0))
    (o : Ribbon (labels m x) (β 0)) (y : Realized m x P X)
    (z : ∀ ⦃ξ⦄, ξ ∈ X → Skips (labels m x) (slit (β 0)) ξ)
    (d : a ∈ labels m x) (e : c ∈ labels m x) (ne : a ≠ c)
    (u : Steps (strand x P X (5*(m+1))) a l c) : 32 ≤ l :=
  h.thirty_two v (h.unique_of_ribbon v g o) y z d e ne u

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
