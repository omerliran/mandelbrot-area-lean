module

public import MandelbrotArea.RimReturnExteriorTree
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
# Adjoining all enlarged inverse images meeting the inner disk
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

@[expose] public def saturation (c : ℂ) (r R : ℝ) (V : Set ℂ) :=
  ball (0:ℂ) r ∪ ⋃ (A₀ : Set ℂ) (_ : Leaf c R V A₀ ∧ (A₀ ∩ ball 0 r).Nonempty), A₀

public lemma included : ball (0:ℂ) r ⊆ saturation c r R V := subset_union_left

public lemma attaches (a : Leaf c R V A₀) (u : (A₀ ∩ ball 0 r).Nonempty) :
    A₀ ⊆ saturation c r R V := fun _ m ↦ .inr (mem_iUnion₂.mpr ⟨_,⟨a,u⟩,m⟩)

namespace Collar
variable (H₁ : Collar c r ε R V)
include H₁

public lemma absorbs (a : Leaf c R V A₀) (m : (A₀ ∩ saturation c r R V).Nonempty) :
    A₀ ⊆ saturation c r R V := by
  obtain ⟨z,p,u|u⟩ := m
  · exact attaches a ⟨z,p,u⟩
  obtain ⟨D,⟨q,w⟩,t⟩ := mem_iUnion₂.mp u
  rcases H₁.nested a q ⟨z,p,t⟩ with k|k
  · exact k.trans (attaches q w)
  exact attaches a (w.mono fun _ e ↦ ⟨k e.1,e.2⟩)

public lemma piece (m : x ∈ saturation c r R V) :
    ∃ S ⊆ saturation c r R V, x ∈ S ∧ 0 ∈ S ∧ IsPreconnected S := by
  have u := mem_ball_self (x:=(0:ℂ)) H₁.pos
  have h := (convex_ball (0:ℂ) r).isPreconnected
  rcases m with t|t
  · exact ⟨_,included,t,u,h⟩
  obtain ⟨A,⟨p,⟨z,j,l⟩⟩,w⟩ := mem_iUnion₂.mp t
  exact ⟨A ∪ ball 0 r,union_subset (attaches p ⟨z,j,l⟩) included,
    Or.inl w,Or.inr u,(H₁.properties p).2.1.union z j l h⟩

public lemma connected : IsPreconnected (saturation c r R V) := by
  apply isPreconnected_of_forall_pair
  intro x s y t
  obtain ⟨A,a,p,q,h⟩ := H₁.piece s
  obtain ⟨D,d,u,w,g⟩ := H₁.piece t
  exact ⟨A ∪ D,union_subset a d,Or.inl p,Or.inr u,h.union 0 q w g⟩

public lemma opened : IsOpen (saturation c r R V) :=
  isOpen_ball.union (isOpen_iUnion fun _ ↦ isOpen_iUnion fun x ↦ (H₁.properties x.1).1)

public lemma edge : saturation c r R V ⊆ ball 0 ((1+ε)*r) := by
  intro x t
  have p := H₁.error
  rcases t with v|v
  · exact ball_subset_ball (by linarith only [mul_pos p H₁.pos] : r ≤ (1+ε)*r) v
  obtain ⟨A,⟨h,⟨y,k,m⟩⟩,w⟩ := mem_iUnion₂.mp v
  exact mem_ball_zero_iff.mpr (((H₁.properties h).2.2 x w y k).trans_lt
    (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp m) (by positivity)))

public lemma outer : saturation c r R V ⊆ ball 0 (2*r) :=
  H₁.edge.trans (ball_subset_ball (by linarith only [H₁.pos,mul_le_mul_of_nonneg_right H₁.small H₁.pos.le]))

end Collar

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
