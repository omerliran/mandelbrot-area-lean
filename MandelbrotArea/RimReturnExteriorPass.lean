module

public import MandelbrotArea.RimReturnExteriorHistory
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
# One-sided pullback with two fixed points off the inverse images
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
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

@[expose] public def Ready (c x y : ℂ) (B r R M : ℝ) : Prop :=
  ∀ {i : ℕ} {f g : ℂ → ℂ} {u v : ℂ}, Chart c R i f g →
    512*R ≤ ‖deriv f 0‖ → u ∈ ball (0:ℂ) (1/64) →
    M ≤ dist (g u) c → v ∈ disk → g v = c → Entry c x y B r R i g v

@[expose] public def Pass (c x y : ℂ) (B r R : ℝ) (i : ℕ) (z : ℂ) :=
  ∃ A f g, History c x y B r R i A ∧ 1024*R ≤ ‖deriv f 0‖ + 2048*R*A ∧
    Chart c R i f g ∧ z ∈ g '' disk

public lemma lower (p : Pins c x y B r) (e : 0 < R) (h : History c x y B r R i A)
    (d : 1024*R ≤ ‖deriv f 0‖ + 2048*R*A) : 512*R ≤ ‖deriv f 0‖ := by
  linarith only [e,d,mul_le_mul_of_nonneg_left (h.bound p) e.le]

public lemma Pass.clear (p : Pins c x y B r) (e : 0 < R)
    (t : Pass c x y B r R i z) (a : Ready c x y B r R M)
    (w : M ≤ dist z c) (l : (quad c)^[i] z ∈ ball 0 R) :
    ∃ A f g, History c x y B r R (i+1) A ∧ 1024*R ≤ ‖deriv f 0‖ + 2048*R*A ∧
      Chart c R i f g ∧ z ∈ g '' disk ∧ c ∉ g '' disk := by
  obtain ⟨A,f,g,b,d,h,m⟩ := t
  by_cases j : c ∈ g '' disk
  · obtain ⟨v,k,q⟩ := j
    have o := lower p e b d
    have s : z ∈ g '' ball 0 (1/64) :=
      h.inner (by linarith only [o,e]) (singleton_subset_iff.mpr m)
        (mapsTo_singleton.mpr l) (mem_singleton _)
    obtain ⟨u,u₀,u₁⟩ := s
    have E := a h o u₀ (by rw [u₁];exact w) k q
    have D := b.add E
    have G := D.bound p
    have B₀ : 1/2 ≤ ‖v‖ := by
      unfold Punctured.loss at G
      nlinarith only [b.nonneg,G,sq_nonneg ‖v‖]
    obtain ⟨φ,F⟩ := trim B₀ (mem_ball_zero_iff.mp k)
    refine ⟨_,_,_,D,?_,h.carve F,?_,h.avoids F k q⟩
    · unfold Punctured.loss
      linarith only [d,F.deriv_loss h.target h.bound h.base]
    rw [image_comp]
    exact ⟨u,F.central u₀,u₁⟩
  exact ⟨_,_,_,b.skip,d,h,m,j⟩

public theorem pass (p : Pins c x y B r) (e : 0 < R)
    (a : Ready c x y B r R M)
    (w : ∀ j, 0 < j → j ≤ i → M ≤ dist ((quad c)^[j] z) c)
    (l : (quad c)^[i] z ∈ ball 0 R) : Pass c x y B r R i z := by
  induction i generalizing z with
  | zero =>
    obtain ⟨f,h,b,d⟩ := start c e (singleton_subset_iff.mpr
      (show z ∈ ball 0 R from l))
    exact ⟨_,_,_,History.zero _ _ _ _ _ _,by rw [d,mul_zero,add_zero],h,
      singleton_subset_iff.mp b⟩
  | succ i ih =>
    rw [iterate_succ_apply] at l
    have t := ih (z:=quad c z) (fun j m v ↦
      by rw [← iterate_succ_apply];exact w _ (Nat.succ_pos _) (by omega)) l
    obtain ⟨A,f,g,b,d,h,m,k⟩ := t.clear p e a (w 1 one_pos (by omega)) l
    obtain ⟨φ,v,o⟩ := h.lift k isPreconnected_singleton (mapsTo_singleton.mpr m)
    exact ⟨_,_,_,b,d,v,singleton_subset_iff.mp o⟩

public theorem inverse (p : Pins c x y B r) (e : 0 < R)
    (a : Ready c x y B r R M)
    (w : ∀ j, 0 < j → j ≤ i → M ≤ dist ((quad c)^[j] z) c)
    (l : (quad c)^[i] z ∈ ball 0 R) :
    ∃ ψ, CentralInverse c i (128*R) ψ ∧ ψ ((quad c)^[i] z) = z := by
  obtain ⟨A,f,g,b,d,h,m⟩ := pass p e a w l
  obtain ⟨u,v⟩ := inverse_on_trace h e (lower p e b d) (singleton_subset_iff.mpr m)
  exact ⟨_,u,v z rfl⟩

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
