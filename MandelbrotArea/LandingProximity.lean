module

public import MandelbrotArea.LandingOrbit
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
# The limiting orbit approaches early critical values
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

public lemma near_post (b : ‖x‖ ≤ 2) (m : 0 < n)
    (s : (quad c)^[n] x = y) (d : 0 < ‖mulAt c x n‖) :
    ∃ i < n, dist (critical i c) y < 9 * ‖mulAt c x n‖ := by
  by_contra! k
  obtain ⟨g,h,u⟩ := land (by positivity) s k
  have w := h.slope Charts.center_mem
  rw [u] at w
  have a : ‖x‖ < ‖deriv g 0‖ / 4 := by
    apply lt_of_mul_lt_mul_left _ d.le
    linarith only [w,d,mul_le_mul_of_nonneg_left b d.le]
  obtain ⟨z,p,t⟩ := koebe_quarter h.ana h.inj (show (0:ℂ) ∈ ball (g 0) (‖deriv g 0‖/4)
    from mem_ball.mpr (by rwa [u,dist_zero_left]))
  have j := h.solves _ p
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero m.ne'
  rw [t,zero_start] at j
  have r := k i (Nat.lt_succ_self _)
  rw [j,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg h.pos.le] at r
  exact (mul_lt_of_lt_one_right h.pos (mem_ball_zero_iff.mp p)).not_ge r

namespace Flat
variable (a : Flat c)

public lemma bounded (s : InfiniteReturns c) (j : ℤ) : ‖a.mark j‖ ≤ 2 := by
  apply mem_closedBall_zero_iff.mp
  apply closure_minimal (s:=range (point c 0)) _ isClosed_closedBall (a.post j)
  rintro _ ⟨n,rfl⟩
  rw [mem_closedBall_zero_iff,point]
  cases n with
  | zero => simp
  | succ n => rw [zero_start];exact critical_bound s.exceptional_mem.1 _

public theorem near (s : InfiniteReturns c) (j : ℤ) (m : 0 < n) :
    ∃ i < n, dist (critical i c) (a.mark (j+1)) * a.weight j <
      9 * a.weight (j-n) := by
  have w := a.product (j-n) n
  rw [sub_add_cancel] at w
  have g := a.action (j-n+1) n
  rw [show j-(n:ℤ)+1+n = j+1 by omega] at g
  have v := pos_of_mul_pos_left ((a.positive _).trans_eq w) (a.positive j).le
  obtain ⟨i,k,p⟩ := near_post (a.bounded s _) m g v
  rw [w,← mul_assoc]
  exact ⟨i,k,mul_lt_mul_of_pos_right p (a.positive j)⟩

end Flat

end Landing

end
end MandelbrotArea.Periods.Ramified
