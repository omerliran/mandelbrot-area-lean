module

public import MandelbrotArea.RimReturnGapExtendDisk
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# Transporting a small return along the connected preimage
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

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

@[expose] public def Avoiding (c x y : ℂ) (q : ℕ) (L δ : ℝ) :=
  ∀ {z : ℂ} {R : ℝ}, Attached c x z q L δ →
    0 < R → R ≤ δ*L^2/4096 → R ≤ dist y ((quad c)^[q] z) →
      Backward.Inverse c ((quad c)^[q] z) z q R

public lemma next (p : 0 < L) (a : 0 < α) (b : 1024*α ≤ 1)
    (h : 1024*α ≤ δ/4096)
    (g : Avoiding c x y q L δ) (w : Attached c x z q L δ)
    (o : 2048*(α*L^2) ≤ dist y z)
    (d : Disk c z q L α θ) (t : 2*θ ≤ α) :
    Disk c z q L (64*α) 4 := by
  have G := d.center a
  have H : Backward.Inverse c ((quad c)^[q] z) z q (1024*α*L^2) := by
    apply g w (by positivity)
    · linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg L)]
    linarith only [G,mul_le_mul_of_nonneg_right t (sq_nonneg L),o,
      dist_triangle y ((quad c)^[q] z) z,mul_pos a (sq_pos_of_pos p)]
  intro i j
  have m := mem_closedBall.mp j
  have D := (Rotor.range H (d.slope p a t) (z:=i)
    (by linarith only [m,mul_pos a (sq_pos_of_pos p)])).1
  linarith only [m,D,G,mul_le_mul_of_nonneg_right t (sq_nonneg L),
    mul_le_mul_of_nonneg_right b (sq_nonneg L),sq_nonneg L,
    dist_triangle ((quad c)^[q] i) ((quad c)^[q] z) i,
    dist_triangle_right ((quad c)^[q] z) i z]

public theorem step (a : 0 < α) (b : 1024*α ≤ 1)
    (h : 1024*α ≤ δ/4096) (e : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ ε ∧
      ∀ {c x y z w : ℂ} {q : ℕ} {L : ℝ}, 0 < L →
        Avoiding c x y q L δ → Attached c x z q L δ →
        dist z x ≤ δ*L^2/8192 → 2048*(α*L^2) ≤ dist y z →
        dist z w ≤ α*L^2 → Disk c z q L α θ →
          Attached c x w q L δ ∧ Disk c w q L α ε := by
  obtain ⟨ν,t,K⟩ := double e
  let θ := min ε (min (α/2) ν)
  have f : 0 < θ := by unfold θ; positivity
  have i : 2*θ ≤ α := by
    linarith only [show θ ≤ α/2 from (min_le_right _ _).trans (min_le_left _ _)]
  have u : θ ≤ ν := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨θ,f,min_le_left _ _,?_⟩
  intro c x y z w q L p G r Z Y D d
  have P := next p a b h G r Y d i
  constructor
  · refine r.grow (convex_closedBall z (α*L^2)).isPreconnected
      (mem_closedBall_self (by positivity)) (mem_closedBall.mpr (by rwa [dist_comm])) ?_
    intro w l
    linarith only [dist_triangle ((quad c)^[q] w) w x,dist_triangle w z x,mem_closedBall.mp l,
      d w l,Z,mul_le_mul_of_nonneg_right h (sq_nonneg L),
      mul_le_mul_of_nonneg_right i (sq_nonneg L),mul_pos a (sq_pos_of_pos p)]
  intro v m
  rw [dist_eq_norm]
  apply K (x:=z) (R:=α*L^2) (by positivity) (by positivity)
    ((iterate_entire c q).sub analyticOnNhd_id)
  · intro y l
    rw [← mul_assoc] at l
    simpa only [Pi.sub_apply,id_eq,← dist_eq_norm] using P y l
  · intro i l
    simpa only [Pi.sub_apply,id_eq,← dist_eq_norm] using d.mono u le_rfl i l
  rw [mem_closedBall]
  linarith only [mem_closedBall.mp m,D,dist_triangle_right v z w]

end Extension

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
