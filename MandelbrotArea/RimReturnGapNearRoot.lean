module

public import MandelbrotArea.RimReturnGapNearHits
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
# A dynamical root at an exact multiple of the return period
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

/-- An arbitrarily small relative disk at a short repelling point
contains a preimage of zero at an exact multiple of the period minus one. -/
public theorem root (t : 1 ≤ T) (a : 0 < α) (κ : ℝ) :
    ∃ M : ℕ, 0 < M ∧ ∀ {c x : ℂ} {k q : ℕ} {L : ℝ},
      Base c k L → InfiniteReturns c → L^2/4 ≤ dist x c → dist x c ≤ T*L^2 →
      Label c k L κ q → M*q ≤ k+1 → (quad c)^[q] x = x → 1 ≤ ‖mulAt c x q‖ →
      ∃ j : ℕ, 0 < j ∧ j ≤ M ∧ ∃ z ∈ ball x (α*L^2),
        (quad c)^[j*q-1] z = 0 := by
  let C := T+4+Rotor.span κ ^ 2
  have l : 1 ≤ C := by unfold C;linarith only [t,sq_nonneg (Rotor.span κ)]
  obtain ⟨M,a₀,F⟩ := hits t a l
  refine ⟨M+1,Nat.succ_pos _,?_⟩
  intro c x k q L H s A D E j h g
  have P := H.pos
  obtain ⟨y,b,u,_⟩ := E.root s
  have W : (quad c)^[q-1] (quad c y) = 0 := by
    rw [← iterate_succ_apply,Nat.succ_eq_add_one,Nat.sub_add_cancel E.1,u]
  have V : dist (quad c y) c ≤ C*L^2 := by
    rw [dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
    apply (pow_le_pow_left₀ (norm_nonneg _) b 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by unfold C;linarith only [t]) (sq_nonneg L)
  have B : L^2/4 ≤ dist (quad c y) c := le_of_not_gt
    (fun l ↦ H.clear.avoids (q-1) (by have := E.2.1;omega) _ (mem_ball.mpr l) W)
  have G : L^2 ≤ C*dist (quad c y) c := by
    have e : 4 ≤ C := by unfold C;linarith only [t,sq_nonneg (Rotor.span κ)]
    linarith only [B,mul_le_mul_of_nonneg_right e (dist_nonneg (x:=quad c y) (y:=c))]
  obtain ⟨i,m,n,z,Z,Q⟩ := F H s A D E.1
    ((Nat.mul_le_mul_right q (Nat.le_succ _)).trans j) h g
    (D.trans (mul_le_mul_of_nonneg_right (by unfold C;linarith only [sq_nonneg (Rotor.span κ)])
      (sq_nonneg L))) V G
  rcases Q with Q|Q
  · refine ⟨i,m,by omega,z,Z,?_⟩
    have U := Nat.mul_pos m E.1
    rw [← Nat.sub_add_cancel U,iterate_succ_apply',quad,add_eq_right] at Q
    exact sq_eq_zero_iff.mp Q
  · refine ⟨i+1,Nat.succ_pos _,by omega,z,Z,?_⟩
    rw [Nat.succ_mul,show i*q+q-1=q-1+i*q by have := E.1; omega,
      iterate_add_apply,Q,W]

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
