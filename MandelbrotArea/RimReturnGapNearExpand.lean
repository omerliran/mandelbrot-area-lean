module

public import MandelbrotArea.RimReturnGapNearIterates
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
# Every short repelling return expands on a prescribed disk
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

/-- Uniformly few expanding iterates can fix one point while remaining
bounded on a common disk in the scale of a shielded orbit. -/
public theorem fixed_count (t : 1 ≤ T) (a : 0 < α) (b : 0 < B) :
    ∃ M : ℕ, ∀ {c x : ℂ} {k : ℕ} {L : ℝ} {ι : Type} [Fintype ι] {N : ι → ℕ},
      Base c k L → InfiniteReturns c → L^2/4 ≤ dist x c → dist x c ≤ T*L^2 →
      Injective N → (∀ i, N i ≤ k+1 ∧ (quad c)^[N i] x = x ∧ 1 ≤ ‖mulAt c x (N i)‖ ∧
        ∀ z ∈ closedBall x (α*L^2), dist ((quad c)^[N i] z) x ≤ B*L^2) →
        Fintype.card ι ≤ M := by
  let d := min 1 (min (α/32) (α/(4*(4*B/α+1))))
  have p : 0 < d := by unfold d;positivity
  have u : d ≤ α/32 := (min_le_right _ _).trans (min_le_left _ _)
  have v : d ≤ α/(4*(4*B/α+1)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨θ,r,F⟩ := no_disk (show 1 ≤ 4*T by linarith only [t]) p (min_le_left _ _)
  obtain ⟨M,G⟩ := compact (show 0 < θ/(4*B) by positivity)
  refine ⟨M,?_⟩
  intro c x k L ι _ N H s A D U Y
  have P := H.pos
  let f := fun i ↦ (quad c)^[N i]
  have h (i) : AnalyticOnNhd ℂ (f i) univ := iterate_entire _ _
  have W (i) : 1 ≤ ‖deriv (f i) x‖ := by
    rw [show deriv (f i) x = mulAt c x (N i) from (state c x (N i)).2.deriv]
    exact (Y i).2.2.1
  have K (i) : InjOn (f i) (ball x (d*L^2)) := by
    apply (radius a b P (h i) (W i) ?_).mono
      (ball_subset_ball (mul_le_mul_of_nonneg_right v (sq_nonneg L)))
    rw [show f i x = x from (Y i).2.1]
    exact (Y i).2.2.2
  by_contra! m
  obtain ⟨i,j,e,J⟩ := G (f:=f) (c:=x) (x:=x) (R:=α*L^2/64) (h:=B*L^2)
    m (by positivity) (by positivity) h (by
      intro i z y
      have z' := (Y i).2.2.2 z (mem_closedBall.mpr (by linarith only [mem_closedBall.mp y]))
      exact z'.trans (by linarith only [mul_nonneg b.le (sq_nonneg L)]))
  have fail (i j : ι) (l : N i < N j)
      (J : ∀ z ∈ closedBall x (2*(α*L^2/64)), dist (f i z) (f j z) ≤ θ/(4*B)*(B*L^2)) :
      False := by
    apply F (x:=x) (half_base H) s (Nat.sub_pos_of_lt l) ((Nat.sub_le _ _).trans (Y j).1)
      (by linarith only [A]) (by linarith only [D])
    intro y g
    have Q : y ∈ ball (f i x) (d*L^2*‖deriv (f i) x‖/4) := by
      rw [show f i x = x from (Y i).2.1,mem_ball]
      linarith only [mem_closedBall.mp g,mul_le_mul_of_nonneg_left (W i)
        (show 0 ≤ d*L^2 by positivity),mul_pos p (sq_pos_of_pos P)]
    obtain ⟨z,Z,rfl⟩ := koebe_quarter' ((h i).mono (subset_univ _)) (K i) Q
    have V := J z (mem_closedBall.mpr (by
      linarith only [mem_ball.mp Z,mul_le_mul_of_nonneg_right u (sq_nonneg L)]))
    unfold f at *
    rw [← iterate_add_apply,Nat.sub_add_cancel l.le,dist_comm]
    exact V.trans (le_of_eq (by field_simp;ring))
  rcases lt_or_gt_of_ne (U.ne e) with l|l
  · exact fail i j l J
  exact fail j i l (fun z y ↦ by rw [dist_comm];exact J z y)


public theorem escape (t : 1 ≤ T) (a : 0 < α) (b : 0 < B) :
    ∃ M : ℕ, 0 < M ∧ ∀ {c x : ℂ} {k q : ℕ} {L : ℝ}, Base c k L → InfiniteReturns c →
      L^2/4 ≤ dist x c → dist x c ≤ T*L^2 → 0 < q → M*q ≤ k+1 →
      (quad c)^[q] x = x → 1 ≤ ‖mulAt c x q‖ →
      ∃ j : ℕ, 0 < j ∧ j ≤ M ∧ ∃ z ∈ closedBall x (α*L^2),
        B*L^2 < dist ((quad c)^[j*q] z) x := by
  obtain ⟨M,F⟩ := fixed_count t a b
  refine ⟨M+1,Nat.succ_pos _,?_⟩
  intro c x k q L H s A D Q v h p
  by_contra! d
  let N := fun i : Fin (M+1) ↦ (i.val+1)*q
  have l : Injective N := fun _ _ e ↦
    Fin.ext (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right Q e))
  have W := F H s A D l (by
    intro i
    have u : i.val+1 ≤ M+1 := i.isLt
    refine ⟨(Nat.mul_le_mul_right q u).trans v,(powers h _).1,?_,d _ (Nat.succ_pos _) u⟩
    rw [show N i = _ from rfl,(powers h _).2,norm_pow]
    exact one_le_pow₀ p)
  rw [Fintype.card_fin] at W
  omega

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
