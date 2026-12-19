module

public import MandelbrotArea.RimReturnGapNearCover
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
# One multiple covers from all repelling points at a common period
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

public lemma repeat_cover (h : U ⊆ V) (d : V ⊆ f^[q] '' U) (m : 0 < n) :
    V ⊆ f^[n*q] '' U := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases l : n = 0
    · simpa only [l,Nat.zero_add,one_mul] using d
    rw [Nat.succ_mul,add_comm,iterate_add,image_comp]
    exact d.trans (image_mono (h.trans (ih (Nat.pos_of_ne_zero l))))

public theorem multiple (t : 1 ≤ T) (a : 0 < α) (b : 1 ≤ B) (κ : ℝ) :
    ∃ M : ℕ, 0 < M ∧ ∀ {c x : ℂ} {k q : ℕ} {L : ℝ},
      Base c k L → InfiniteReturns c → L^2/4 ≤ dist x c → dist x c ≤ T*L^2 →
      Label c k L κ q → M*q ≤ k+1 → (quad c)^[q] x = x → 1 ≤ ‖mulAt c x q‖ →
      closedBall c (B*L^2) ⊆ ((quad c)^[M*q]) '' ball x (α*L^2) := by
  let C := α+T+B
  have u : 1 ≤ C := by unfold C;linarith only [a,t,b]
  obtain ⟨M,a₀,F⟩ := cover t a u κ
  have W := Nat.le_of_dvd (Nat.factorial_pos M) (Nat.dvd_factorial a₀ le_rfl)
  refine ⟨M.factorial,Nat.factorial_pos _,?_⟩
  intro c x k q L H s A D E m h g
  obtain ⟨j,J,Y,Q,_⟩ := F H s A D E ((Nat.mul_le_mul_right q W).trans m) h g
  have S : C*L^2 ≤ (C*L)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [u]) (sq_nonneg L)
  have V : closedBall c (B*L^2) ⊆ closedBall c ((C*L)^2) :=
    closedBall_subset_closedBall
      ((mul_le_mul_of_nonneg_right (by unfold C;linarith only [a,t] : B ≤ C) (sq_nonneg L)).trans S)
  have N : ball x (α*L^2) ⊆ closedBall c ((C*L)^2) := by
    intro y e
    rw [mem_closedBall]
    apply le_trans _ S
    unfold C
    linarith only [D,mem_ball.mp e,dist_triangle y x c,
      mul_nonneg (one_pos.trans_le b).le (sq_nonneg L)]
  obtain ⟨n,l⟩ := Nat.dvd_factorial J Y
  have i : 0 < n := by
    have : 0 < j*n := l ▸ Nat.factorial_pos M
    exact Nat.pos_of_mul_pos_left this
  rw [l,mul_comm j,mul_assoc]
  exact V.trans (repeat_cover N Q i)

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
