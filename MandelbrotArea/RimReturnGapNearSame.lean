module

public import MandelbrotArea.RimReturnGapNearTogether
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
# One earlier iterate covers from every weak visit at once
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

/-- Synchronization costs a bounded factor in time. The source disk
around each visit may be arbitrarily small relative to the shield. -/
public theorem same (t : 1 ≤ T) (a : 0 < α) (b : 1 ≤ B) (u : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k : ℕ} {L : ℝ} {I : Finset ℕ},
      Base c k L → InfiniteReturns c → I.Nonempty →
      (∀ i ∈ I, 0 < i ∧ i ≤ k+1 ∧ ‖dyn c i‖ ≤ θ ∧ dist (critical i c) c ≤ T*L^2) →
      ∃ j : ℕ, 0 < j ∧ (u+1)*j ≤ k+1 ∧
        ∀ i ∈ I, closedBall c (B*L^2) ⊆ ((quad c)^[j]) '' ball (critical i c) (α*L^2) := by
  let C := T+α+B
  have d : 1 ≤ C := by unfold C;linarith only [a,b,t]
  obtain ⟨κ,N,M,_,_,n,p,F,G⟩ := weak_cover t a d
  obtain ⟨θ,o,W⟩ := G (N*(u+1))
  refine ⟨θ,o,?_⟩
  intro c k L I H s h U
  have P := H.pos
  obtain ⟨j,J,K,Q⟩ := together (f:=quad c) (X:=fun i ↦ ball (critical i c) (α*L^2))
    (V:=closedBall c (C*L^2)) (k:=k+1) (b:=u+1) p n (F H s).le
    (fun _ e ↦ (mem_periods.mp e).1) h (by
      intro i e z Z
      rw [mem_closedBall]
      unfold C
      linarith only [mem_ball.mp Z,(U i e).2.2.2,dist_triangle z (critical i c) c,
        mul_nonneg (one_pos.trans_le b).le (sq_nonneg L)]) (by
      intro i e
      obtain ⟨g,l,Y,D⟩ := U i e
      obtain ⟨q,E,A,R⟩ := W H s g l Y D
      exact ⟨q,E,((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans A).trans l,R⟩)
  refine ⟨j,J,K,fun i e ↦ ?_⟩
  exact (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right
    (by unfold C;linarith only [a,t] : B ≤ C) (sq_nonneg L))).trans (Q i e)

public theorem simultaneous (w : 1 ≤ B) (t : 1 ≤ T) (a : 0 < α) (b : 1 ≤ A) (u : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {k : ℕ} {I : Finset ℕ},
      InfiniteReturns c → Shielded c k B → I.Nonempty →
      (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T*‖critical k c‖ ∧ ‖dyn c (i+1)‖ ≤ θ) →
      ∃ j : ℕ, 0 < j ∧ (u+1)*j ≤ k+1 ∧
        ∀ i ∈ I, closedBall c (A*‖critical k c‖^2) ⊆
          ((quad c)^[j]) '' ball (critical (i+1) c) (α*‖critical k c‖^2) := by
  obtain ⟨β,p,v,H⟩ := Extension.base w
  have X : 1 ≤ (T/β)^2 := one_le_pow₀ ((one_le_div p).mpr (v.trans t))
  have J : 1 ≤ A/β^2 := (one_le_div (by positivity)).mpr ((pow_le_one₀ p.le v).trans b)
  obtain ⟨θ,g,F⟩ := same X a J u
  refine ⟨θ,g,?_⟩
  intro c k I s h l U
  obtain ⟨j,m,r,Q⟩ := F (H s.exceptional_mem.2 h) s (l.image (·+1)) (by
    intro i e
    obtain ⟨i,y,rfl⟩ := Finset.mem_image.mp e
    obtain ⟨n,z,d⟩ := U i y
    refine ⟨Nat.succ_pos _,by omega,d,?_⟩
    rw [square_distance,← mul_pow,← mul_assoc,div_mul_cancel₀ _ p.ne']
    exact pow_le_pow_left₀ (norm_nonneg _) z 2)
  refine ⟨j,m,r,?_⟩
  intro i e
  have Z := Q (i+1) (Finset.mem_image_of_mem _ e)
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)] at Z
  exact Z.trans (image_mono (ball_subset_ball (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ p.le v)) a.le)))

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
