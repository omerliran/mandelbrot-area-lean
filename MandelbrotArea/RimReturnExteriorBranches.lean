module

public import MandelbrotArea.RimReturnExteriorPull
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
# The full disk buffer on each exterior first-return branch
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

public lemma Nice.disjoint (s : Nice c r U) (i : U ⊆ ball 0 R)
    (h : CentralInverse c k R ψ)
    (u : (quad c)^[k] y ∈ U) (b : ψ ((quad c)^[k] y) = y) (l : j < k)
    (e : (quad c)^[j] y ∉ U) : Disjoint ((quad c)^[j] '' (ψ '' U)) U := by
  by_contra d
  have f := s.connected.image ψ (h.ana.continuousOn.mono i)
  have m := f.image ((quad c)^[j]) (iterate_entire c j).continuous.continuousOn
  have t : (quad c)^[j] '' (ψ '' U) ⊆ U := by
    apply s.pull (k:=k-j) m (Set.not_disjoint_iff_nonempty_inter.mp d)
    rintro _ ⟨_,⟨x,v,rfl⟩,rfl⟩
    rw [← iterate_add_apply,Nat.sub_add_cancel l.le,h.inv _ (i v)]
    exact v
  exact e (t ⟨y,⟨_,u,b⟩,rfl⟩)

namespace Collar
variable (H₁ : Collar c r ε R V)
include H₁

public lemma buffer (h : CentralInverse c k R ψ) (l : 0 < k)
    (p : y ∈ saturation c r R V) (v : r/2 ≤ ‖y‖)
    (u : (quad c)^[k] y ∈ saturation c r R V) (b : ψ ((quad c)^[k] y) = y) :
    MapsTo ψ (ball 0 (256*r)) (saturation c r R V \ closedBall 0 (r/4)) := by
  have a := H₁.core (H₁.outer u)
  have s := H₁.absorbs (show Leaf c R V (ψ '' V) from ⟨k,l,ψ,h,rfl⟩)
    ⟨y,⟨_,a,b⟩,p⟩
  intro z m
  have q := H₁.nice.inner m
  refine ⟨s (mem_image_of_mem _ q),?_⟩
  intro w
  have d := H₁.narrow h l a q
  rw [b] at d
  linarith only [d,v,H₁.pos,mem_closedBall_zero_iff.mp w,
    mul_le_mul_of_nonneg_right H₁.small (norm_nonneg (ψ z))]

public theorem finished : Couple c r ε (saturation c r R V) := by
  refine ⟨H₁.saturated,H₁.edge,?_⟩
  intro y k l p v u m
  have q : Periods.Backward.Clear c y k (r/2) := by
    intro j w
    rcases Nat.eq_zero_or_pos j with rfl|t
    · exact v
    exact (half_lt_self H₁.pos).le.trans
      (le_of_not_gt fun e ↦ m j t w (included (mem_ball_zero_iff.mpr e)))
  obtain ⟨ψ,h,b⟩ := H₁.lift q (mem_ball_zero_iff.mp (H₁.outer u)).le
  have d := ball_subset_ball (x:=(0:ℂ)) H₁.wide
  have i := H₁.outer.trans (H₁.core.trans H₁.spans)
  exact ⟨ψ,⟨mul_pos (by norm_num) H₁.pos,h.ana.mono d,fun z w ↦ h.inv z (d w)⟩,
    b,H₁.buffer h l p v u b,fun j a t ↦ H₁.saturated.disjoint i h u b t (m j a t)⟩

end Collar

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
