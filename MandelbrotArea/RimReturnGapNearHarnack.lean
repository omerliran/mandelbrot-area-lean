module

public import MandelbrotArea.RimReturnGapPowerDiaCommon
public import MandelbrotArea.RimReturnGapRotorError
public import MandelbrotArea.RamifiedHarmonic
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
# A fixed point near a short near-return unless a disk is close to the identity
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

public lemma force (e : 0 < ε) (r : 0 < R) (p : 0 < L)
    (a : AnalyticOnNhd ℂ f (ball x R)) (u : ∀ z ∈ ball x R, ‖f z‖ < 3*L^2)
    (b : ‖f x‖ ≤ (ε^3/9)*L^2) (l : z ∈ closedBall x (R/2)) (w : ε*L^2 < ‖f z‖) :
    ∃ y ∈ ball x R, f y = 0 := by
  by_contra! v
  have J : dist x z ≤ R/2 := by rw [dist_comm];exact mem_closedBall.mp l
  have Z : z ∈ ball x R := by rw [mem_ball,dist_comm];linarith only [J,r]
  have W := Ramified.lower_norm a v u Z
  have U : 1+2*dist x z/(R-dist x z) ≤ 3 := by
    have Q : 0 < R-dist x z := by linarith only [J,r]
    have H : 2*dist x z/(R-dist x z) ≤ 2 :=
      (div_le_iff₀ Q).mpr (by linarith only [J])
    linarith only [H]
  have X := norm_pos_iff.mpr (v _ (mem_ball_self r))
  have Q := Real.log_le_log X b
  have M := Real.log_lt_log (by positivity) w
  have E := mul_le_mul_of_nonneg_right U (sub_nonneg.mpr
    (Real.log_le_log (norm_pos_iff.mpr (v _ Z)) (u _ Z).le))
  rw [show (9:ℝ)=3^2 by norm_num,Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at Q
  rw [Real.log_mul e.ne' (by positivity)] at M
  rw [Real.log_mul (by positivity) (by positivity)] at W E
  norm_num only [Real.log_pow, Nat.cast_ofNat] at Q M W E
  linarith only [W,E,M,Q]

public theorem nearby (t : 1 ≤ T) (o : α ≤ 1) (a : 0 < δ) (l : δ ≤ α/8) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c x y : ℂ} {k q : ℕ} {L : ℝ},
      Base c k L → InfiniteReturns c → 0 < q → q ≤ k+1 →
      L^2 ≤ dist x c → dist x c ≤ T*L^2 →
      Backward.Inverse c y x q (α*L^2) → ‖mulAt c x q‖ ≤ 2 →
      dist x y ≤ η*L^2 → ∃ z ∈ ball x (δ*L^2), (quad c)^[q] z = z := by
  obtain ⟨ε,e,F⟩ := no_disk t (show 0 < δ by assumption) (by linarith only [l,o])
  refine ⟨min (ε^3/9) 1,by positivity,?_⟩
  intro c x y k q L h s b j m v g u d
  have P := h.pos
  have Y : (quad c)^[q] x = y := by
    obtain ⟨f,U,rfl⟩ := g
    simpa using U.solves 0 origin
  have W := F h s b j m v
  unfold Disk at W
  push Not at W
  obtain ⟨z,H,G⟩ := W
  let f := fun w ↦ (quad c)^[q] w-w
  have A : AnalyticOnNhd ℂ f (ball x (δ*L^2)) :=
    ((iterate_entire c q).sub analyticOnNhd_id).mono (subset_univ _)
  have I (w) (E : w ∈ ball x (δ*L^2)) : ‖f w‖ < 3*L^2 := by
    have B : dist w x < α*L^2/8 := (mem_ball.mp E).trans_le (by
      linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg L)])
    have U := (Rotor.range g u B).1
    have V := d.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg L))
    unfold f
    rw [← dist_eq_norm]
    linarith only [U,V,mul_le_mul_of_nonneg_right o (sq_nonneg L),B,
      sq_pos_of_pos P,dist_triangle ((quad c)^[q] w) y w,dist_triangle w x y,dist_comm y w]
  obtain ⟨w,Q,E⟩ := force e (by positivity) P A I (by
    unfold f;rw [← dist_eq_norm,Y,dist_comm]
    exact d.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg L)))
    (show z ∈ closedBall x (δ*L^2/2) by
      rw [mem_closedBall]
      linarith only [mem_closedBall.mp H,mul_pos a (sq_pos_of_pos P)])
    (by rw [dist_eq_norm] at G;exact G)
  exact ⟨w,Q,sub_eq_zero.mp E⟩

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
