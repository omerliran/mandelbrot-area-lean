module

public import MandelbrotArea.RayStripLift
public import MandelbrotArea.RayStripSide
public import MandelbrotArea.RayStripRepair
public import MandelbrotArea.RayStripBypass

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A strip and bypass at every inverse depth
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

/-- Transfer the bypass along with a prescribed lifted chart. The
endpoint sign determines whether the opposite-chart repair is needed. -/
public theorem Rays.bypass (v : Rays m x P β) (w : Cycles m x P) (d : 0 < m)
    (h : RayChart (labels m x) (β i) L C₀)
    (u : RayChart (labels m x) (β (i+1)) L C₁)
    (e : ∀ y ∈ insert (0,0) (band L), (P ∘ quad x) (C₁ y) = C₀ y)
    (p : 0 < ε) (q : ε < L) (b' : Bypass (labels m x) (β i) C₀ ε B₀) :
    ∃ B₁, Bypass (labels m x) (β (i+1)) C₁ ε B₁ := by
  obtain ⟨K,l,f,z⟩ := b'.lift u w d q e
  have g (r : Icc (0:ℝ) ε) (t : 0 < r.val) (s : I) :
      K r s ∉ labels m x ∧ K r s ∉ slit (β (i+1)) :=
    v.free_preimage i (by rw [f]; exact b'.free r t s) w
  have j (r : Icc (0:ℝ) ε) (t : 0 < r.val) (s : I) :
      -(K r s) ∉ labels m x ∧ -(K r s) ∉ slit (β (i+1)) :=
    v.free_preimage i (by rw [negate_project,f]; exact b'.free r t s) w
  have sign (r : Icc (0:ℝ) ε) :
      (P ∘ quad x) (K r 1) = (P ∘ quad x) (C₁ (r.val,r.val)) := by
    rw [f,b'.right,e _ (band_upper q)]
  rcases u.side p q sign with y|y
  · exact ⟨K,l,y,z,g⟩
  exact u.repair p q l y z g j (fun _ t => h.opposite w u e t)

/-- A single chart and bypass on the original ray suffice at all
later depths, including arbitrarily many critical steps. -/
public theorem Rays.ribbon (v : Rays m x P β) (w : Cycles m x P) (d : 0 < m)
    (a : Ribbon (labels m x) (β 0)) (j : ℕ) :
    Ribbon (labels m x) (β j) := by
  induction j with
  | zero => exact a
  | succ j ih =>
    obtain ⟨_,L,C,h,ε,p,q,B,b'⟩ := ih
    obtain ⟨C₁,u,e⟩ := v.chart w d h
    exact ⟨v.marked _,L,C₁,u,ε,p,q,v.bypass w d h u e p q b'⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
