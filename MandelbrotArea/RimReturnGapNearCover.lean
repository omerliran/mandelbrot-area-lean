module

public import MandelbrotArea.RimReturnGapNearRoot
public import MandelbrotArea.RescaleCrowdCover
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
# Uniform covering by a bounded multiple of a short period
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

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

namespace NearlyNeutral
variable {N : ℕ}

public lemma reverse (H : Base c k L) (u : n ≤ k) (A : L^2/4 ≤ dist x c)
    (h : (quad c)^[n] z = 0) (e : (quad c)^[n+1] x = x) :
    L ≤ 8*dist z x*‖mulAt c z n‖ := by
  have p := H.pos
  obtain ⟨g,Y,b⟩ := land (half_pos p) h (fun i l ↦ by
    rw [dist_zero_right]
    exact (half_le_self p.le).trans (H.earlier i (l.le.trans u)))
  have W : ‖deriv g 0‖ ≤ 4*dist z x := by
    by_contra! V
    have D : x ∈ ball (g 0) (‖deriv g 0‖/4) := by
      rw [mem_ball,b,dist_comm];linarith only [V]
    obtain ⟨t,q,m⟩ := koebe_quarter Y.ana Y.inj D
    have T := Y.solves t q
    rw [m,zero_add] at T
    rw [iterate_succ_apply',T,quad] at e
    have F : ‖((L/2:ℝ):ℂ)*t‖ < L/2 := Backward.inner (half_pos p) q
    rw [← e,dist_eq_norm,add_sub_cancel_right,norm_pow] at A
    linarith only [A,pow_lt_pow_left₀ F (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)]
  have S := Y.slope Charts.center_mem
  rw [b] at S
  linarith only [S,mul_le_mul_of_nonneg_right W (norm_nonneg (mulAt c z n))]

/-- In phase space a disk about the periodic point covers any prescribed
scaled central disk at a bounded multiple of its period. The same multiple
has a nearby preimage of zero just before the last step. -/
public theorem cover (t : 1 ≤ T) (a : 0 < α) (b : 1 ≤ B) (κ : ℝ) :
    ∃ M : ℕ, 0 < M ∧ ∀ {c x : ℂ} {k q : ℕ} {L : ℝ},
      Base c k L → InfiniteReturns c → L^2/4 ≤ dist x c → dist x c ≤ T*L^2 →
      Label c k L κ q → M*q ≤ k+1 → (quad c)^[q] x = x → 1 ≤ ‖mulAt c x q‖ →
      ∃ j : ℕ, 0 < j ∧ j ≤ M ∧
        closedBall c ((B*L)^2) ⊆ ((quad c)^[j*q]) '' ball x (α*L^2) ∧
        ∃ z ∈ ball x (α*L^2/2), (quad c)^[j*q-1] z = 0 ∧
          50688*π*(B*L) < α*L^2/2*‖mulAt c z (j*q-1)‖ := by
  have p := one_pos.trans_le b
  let δ := α/(32*50688*π*B+2)
  have w : 0 < δ := by unfold δ;positivity
  obtain ⟨M,a₀,F⟩ := root t w κ
  refine ⟨M,a₀,?_⟩
  intro c x k q L H s A D E m h g
  have P := H.pos
  obtain ⟨j,J,U,z,Z,Q⟩ := F H s A D E m h g
  have e := Nat.mul_pos J E.1
  have Y := (Nat.mul_le_mul_right q U).trans m
  have V := reverse H (show j*q-1 ≤ k by omega) A Q
    (by rw [Nat.sub_add_cancel e];exact (powers h _).1)
  have d : (32*50688*π*B+2)*δ = α := by unfold δ;field_simp
  have o : (32*50688*π*B+2)*dist z x < α*L^2 := by
    rw [← d,mul_assoc (32*50688*π*B+2)]
    exact mul_lt_mul_of_pos_left (mem_ball.mp Z) (by positivity)
  have Z₀ : z ∈ ball x (α*L^2/2) := mem_ball.mpr
    (by linarith only [o,show 0 ≤ 32*50688*π*B*dist z x by positivity])
  have X : 50688*π*(B*L) < α*L^2/2*‖mulAt c z (j*q-1)‖ := by
    linarith only [mul_le_mul_of_nonneg_right o.le (norm_nonneg (mulAt c z (j*q-1))),
      mul_le_mul_of_nonneg_left V (show 0 ≤ 50688*π*B by positivity),
      show 0 < 50688*π*(B*L) by positivity,V,P]
  refine ⟨j,J,U,?_,z,Z₀,Q,X⟩
  have G := Crowd.covers (by positivity) Q X (by positivity)
  rw [Nat.sub_add_cancel e] at G
  apply G.trans
  apply image_mono
  intro y r
  exact mem_ball.mpr (by linarith only [mem_ball.mp r,mem_ball.mp Z₀,dist_triangle y z x])

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
