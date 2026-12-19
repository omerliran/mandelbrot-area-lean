module

public import MandelbrotArea.RimReturnExteriorThin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Nesting of enlarged inverse images of a nice neighborhood
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

variable {V A₀ D₀ W : Set ℂ}

@[expose] public def Leaf (c : ℂ) (R : ℝ) (V A₀ : Set ℂ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ ψ, CentralInverse c k R ψ ∧ A₀ = ψ '' V

namespace Collar
variable (H₁ : Collar c r ε R V)
include H₁

public lemma branch (h : CentralInverse c k R ψ) (d : IsPreconnected S)
    (m : (S ∩ ψ '' V).Nonempty) (u : MapsTo ((quad c)^[k]) S V) :
    S ⊆ ψ '' V := by
  obtain ⟨_,a,x,b,rfl⟩ := m
  have e : ψ ((quad c)^[k] (ψ x)) = ψ x := by rw [h.inv _ (H₁.spans b)]
  have l : 2*(256*r) < R := by linarith only [H₁.pos,H₁.wide]
  exact fun z t ↦ ⟨_,u t,trace h l d a e (u.mono_right H₁.nice.outer) z t⟩

public lemma contains (p : CentralInverse c k R ψ) (q : CentralInverse c i R φ)
    (l : k ≤ i) (m : (φ '' V ∩ ψ '' V).Nonempty) : φ '' V ⊆ ψ '' V := by
  have d := H₁.nice.connected.image φ (q.ana.continuousOn.mono H₁.spans)
  apply H₁.branch p d m
  rw [mapsTo_iff_image_subset]
  have z := d.image ((quad c)^[k]) (iterate_entire c k).continuous.continuousOn
  apply H₁.nice.pull (k:=i-k) z
  · obtain ⟨_,a,y,b,rfl⟩ := m
    exact ⟨y,⟨ψ y,a,p.inv y (H₁.spans b)⟩,b⟩
  rintro _ ⟨_,⟨x,b,rfl⟩,rfl⟩
  rw [← iterate_add_apply,Nat.sub_add_cancel l,q.inv x (H₁.spans b)]
  exact b

public theorem nested (p : Leaf c R V A₀) (q : Leaf c R V D₀)
    (m : (A₀ ∩ D₀).Nonempty) : A₀ ⊆ D₀ ∨ D₀ ⊆ A₀ := by
  obtain ⟨k,_,ψ,h,rfl⟩ := p
  obtain ⟨i,_,φ,g,rfl⟩ := q
  rcases le_total i k with l|l
  · exact .inl (H₁.contains g h l m)
  exact .inr (H₁.contains h g l (by rw [inter_comm];exact m))

public lemma properties (a : Leaf c R V A₀) :
    IsOpen A₀ ∧ IsPreconnected A₀ ∧ ∀ x ∈ A₀, ∀ y ∈ A₀, ‖x‖ ≤ (1+ε)*‖y‖ := by
  obtain ⟨k,p,ψ,h,rfl⟩ := a
  refine ⟨open_image h H₁.nice.opened H₁.spans,
    H₁.nice.connected.image ψ (h.ana.continuousOn.mono H₁.spans),?_⟩
  rintro _ ⟨x,s,rfl⟩ _ ⟨y,t,rfl⟩
  exact H₁.narrow h p s t

end Collar

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
