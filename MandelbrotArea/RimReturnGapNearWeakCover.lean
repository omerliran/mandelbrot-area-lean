module

public import MandelbrotArea.RimReturnGapNearMultiple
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
# Early covering times for weak derivatives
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

/-- The same list of short periods covers the central disk from all weak
visits. The multiplier of the period is fixed before the time fraction. -/
public theorem weak_cover (t : 1 ≤ T) (a : 0 < α) (b : 1 ≤ B) :
    ∃ κ : ℝ, ∃ N M : ℕ, 0 < κ ∧ κ < 1 ∧ 0 < N ∧ 0 < M ∧
      (∀ {c : ℂ} {k : ℕ} {L : ℝ}, Base c k L → InfiniteReturns c →
        (periods c k L κ).card < N) ∧
      ∀ u : ℕ, ∃ θ : ℝ, 0 < θ ∧
        ∀ {c : ℂ} {k i : ℕ} {L : ℝ}, Base c k L → InfiniteReturns c →
          0 < i → i ≤ k+1 → ‖dyn c i‖ ≤ θ → dist (critical i c) c ≤ T*L^2 →
          ∃ q ∈ periods c k L κ, (u+1)*(M*q) ≤ i ∧
            closedBall c (B*L^2) ⊆ ((quad c)^[M*q]) '' ball (critical i c) (α*L^2) := by
  obtain ⟨κ,N,p,r,G,F⟩ := finite t
  obtain ⟨M,l,E⟩ := multiple (show 1 ≤ T+1 by linarith only [t]) (half_pos a) b κ
  refine ⟨κ,N+1,M,p,r,Nat.succ_pos _,l,fun H s ↦ (G H s).trans (Nat.lt_succ_self N),?_⟩
  intro u
  let δ := min (α/2) (1/2)
  have w : 0 < δ := by unfold δ;positivity
  obtain ⟨θ,j,W⟩ := F 1 ((u+1)*M) δ w
  refine ⟨θ,j,?_⟩
  intro c k i L H s A D Z X
  have P := H.pos
  obtain ⟨q,Q,_,v,x,Y,V,_⟩ := W H s A D Z X
  rw [mul_assoc] at v
  have L₀ : L^2 ≤ dist (critical i c) c := by
    rw [← Nat.sub_add_cancel A,square_distance]
    exact pow_le_pow_left₀ P.le (H.earlier _ (by omega)) 2
  have R : dist x (critical i c) < 1/2*L^2 :=
    V.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg L))
  have J : L^2/4 ≤ dist x c := by
    linarith only [R,L₀,dist_triangle_left (critical i c) c x,sq_nonneg L,dist_comm x c]
  have S : dist x c ≤ (T+1)*L^2 := by
    linarith only [R,X,dist_triangle x (critical i c) c,sq_nonneg L]
  have O : M*q ≤ k+1 :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos u)).trans (v.trans D)
  refine ⟨q,Q,v,(E H s J S (mem_periods.mp Q) O Y.returns Y.repels.le).trans (image_mono ?_)⟩
  intro z e
  rw [mem_ball]
  linarith only [mem_ball.mp e,dist_triangle z x (critical i c),
    V.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg L))]

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
