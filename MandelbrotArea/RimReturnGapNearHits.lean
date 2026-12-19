module

public import MandelbrotArea.RimReturnGapNearExpand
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
# The orbit of each small disk at a short repelling point hits prescribed targets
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

public theorem hits (t : 1 ≤ T) (a : 0 < α) (b : 1 ≤ B) :
    ∃ M : ℕ, 0 < M ∧ ∀ {c x u v : ℂ} {k q : ℕ} {L : ℝ},
      Base c k L → InfiniteReturns c → L^2/4 ≤ dist x c → dist x c ≤ T*L^2 →
      0 < q → M*q ≤ k+1 → (quad c)^[q] x = x → 1 ≤ ‖mulAt c x q‖ →
      dist x u ≤ B*L^2 → dist v u ≤ B*L^2 → L^2 ≤ B*dist v u →
      ∃ j : ℕ, 0 < j ∧ j ≤ M ∧ ∃ z ∈ ball x (α*L^2),
        (quad c)^[j*q] z = u ∨ (quad c)^[j*q] z = v := by
  have p := one_pos.trans_le b
  have q₀ : 1 ≤ B^2 := one_le_pow₀ b
  have r := one_pos.trans_le (Punctures.cost_one q₀ 2)
  obtain ⟨M,a₀,F⟩ := escape t (half_pos a) (show 0 < (Punctures.cost 2 (B^2)+1)*B by positivity)
  refine ⟨M,a₀,?_⟩
  intro c x u v k q L H s A D Q l h g U V W
  have P := H.pos
  have E : v-u ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e,dist_self,mul_zero] at W
    exact (sq_pos_of_pos P).not_ge W
  obtain ⟨j,m,n,z,X,J⟩ := F H s A D Q l h g
  refine ⟨j,m,n,?_⟩
  by_contra! y
  let f := (quad c)^[j*q]
  have d : Core x (α*L^2) (α/2*L^2) (α/2*L^2) 2 :=
    ⟨by positivity,by linarith only [mul_pos a (sq_pos_of_pos P)],by linarith⟩
  have Y := (Rescaling.carry (f:=fun t ↦ f t-u) (g:=fun _ ↦ v-u) d
    (mem_closedBall_self (by positivity)) X q₀
    (((iterate_entire c (j*q)).mono (subset_univ _)).fun_sub analyticOnNhd_const)
    analyticOnNhd_const (fun t b ↦ sub_ne_zero.mpr (y t b).1) (fun _ _ ↦ E)
    (fun t b e ↦ (y t b).2 (sub_left_inj.mp e))).upper
  rw [show f x = x from (powers h _).1,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm] at Y
  have L₀ : dist x u ≤ B^2*dist v u :=
    U.trans (by linarith only [mul_le_mul_of_nonneg_left W p.le])
  apply J.not_ge
  exact (dist_triangle_right (f z) x u).trans (by
    linarith only [Y L₀,U,mul_le_mul_of_nonneg_left V r.le])

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
