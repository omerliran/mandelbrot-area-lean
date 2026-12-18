module

public import MandelbrotArea.RimReturnScale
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
# Derivative growth before the final visit to a connected set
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

/-- This expansion is uniform over the topology and shape of U,
including connected sets of empty interior. -/
public theorem Missing.connected (a : Missing c) (s : InfiniteReturns c)
    (e : 0 < ε) (C : ℝ) (t : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R m U x y}, 0 < R → R < δ → IsPreconnected U →
      (0:ℂ) ∈ U → U ⊆ closedBall 0 (256*R) → y ∈ U → R ≤ ‖y‖ →
      (quad c)^[m] x = y → (∀ j < m, 2*R ≤ ‖(quad c)^[j] x‖) →
      (∀ j < m, (quad c)^[j] x ∉ Shape.tube U (ε*R)) →
      dist x c ≤ (C*R)^2 → K ≤ R * ‖mulAt c x m‖ := by
  obtain ⟨α,r,p,q,u,h⟩ := Shape.scale (half_pos e)
  obtain ⟨δ,d,w⟩ := a.shape_factor s p q u (half_pos e) C t
  refine ⟨δ,d,?_⟩
  intro R m U x y o j l b z v m₀ E k N A
  obtain ⟨F,f,t₀,H,P,S,Y,V,M⟩ := h (c:=c) o l b z v
  apply w o j H P S Y (E.trans V.symm) k _ A (by rw [V];exact m₀)
  intro i h₀ z₀ a₀
  obtain ⟨g,G,B⟩ := M a₀
  by_contra! T
  exact N i h₀ ⟨_,G,by linarith only [B,T,dist_triangle ((quad c)^[i] x) (F z₀) g]⟩

/-- A point with an earlier derivative smaller by any fixed factor
occurs in every thin connected neighborhood of a sufficiently close
return from zero. The time k=0 is allowed. -/
public theorem Missing.connected_drop (a : Missing c) (s : InfiniteReturns c)
    (e : 0 < ε) (l : ε ≤ 1) (t : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R n U}, 0 < R → R < δ → IsPreconnected U →
      ball 0 (2*R) ⊆ U → U ⊆ closedBall 0 (256*R) →
      critical n c ∈ U → R ≤ ‖critical n c‖ →
      ∃ k ≤ n, (quad c)^[k] 0 ∈ Shape.tube U (ε*R) ∧
        K*‖dyn c k‖ < ‖dyn c (n+1)‖ := by
  classical
  obtain ⟨δ,d,w⟩ := a.connected s e 257 t
  refine ⟨δ,d,?_⟩
  intro R n U p u h b z m q
  have y := b (mem_ball_self (by positivity : 0 < 2*R))
  let Q := fun k ↦ (quad c)^[k] 0 ∈ Shape.tube U (ε*R)
  let k := Nat.findGreatest Q n
  have i : k ≤ n := Nat.findGreatest_le _
  have j : Q k := Nat.findGreatest_spec (Nat.zero_le n)
    (show Q 0 from ⟨0,y,by rw [iterate_zero_apply,dist_self];positivity⟩)
  let N := n-k
  have E : (quad c)^[N] (quad c ((quad c)^[k] 0)) = critical n c := by
    rw [← iterate_succ_apply' (quad c),← iterate_add_apply,
      show N+(k+1)=n+1 by unfold N;omega,zero_start]
  have W (r : ℕ) (a₀ : r < N) :
      (quad c)^[r] (quad c ((quad c)^[k] 0)) ∉ Shape.tube U (ε*R) := by
    rw [← iterate_succ_apply' (quad c),← iterate_add_apply]
    exact Nat.findGreatest_is_greatest (P:=Q) (n:=n) (k:=r+k.succ)
      (by change k < _;omega) (by omega)
  have Y (r : ℕ) (a₀ : r < N) : 2*R ≤ ‖(quad c)^[r] (quad c ((quad c)^[k] 0))‖ := by
    by_contra! e₀
    exact W r a₀ ⟨_,b (mem_ball_zero_iff.mpr e₀),by rw [dist_self];positivity⟩
  have G : dist (quad c ((quad c)^[k] 0)) c ≤ (257*R)^2 := by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    obtain ⟨x,g,J⟩ := j
    have M := dist_triangle ((quad c)^[k] 0) x 0
    rw [dist_zero_right,dist_zero_right] at M
    linarith only [M,J,mem_closedBall_zero_iff.mp (z g),mul_le_of_le_one_left p.le l]
  have D := w p u h y z m q E Y W G
  refine ⟨k,i,j,?_⟩
  rw [← lt_div_iff₀ (norm_pos_iff.mpr (s.nonzero k)),
    Landing.ratio s (show n+1 = N+k+1 by unfold N;omega),size,zero_start]
  linarith only [D,t,mul_le_mul_of_nonneg_right q
    (norm_nonneg (mulAt c (quad c ((quad c)^[k] 0)) N))]

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
