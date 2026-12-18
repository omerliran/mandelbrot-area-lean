module

public import MandelbrotArea.RimReturnDirectedDrop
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
# A centered neighborhood of the same slow critical return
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

namespace Cluster

public lemma expand (t : 0 < η) (l : η ≤ 1) (p : 0 < ‖w‖)
    (q : ‖w‖ ≤ ‖x‖) (d : dist x w ≤ (η^2/16)*‖w‖) :
    ‖x‖ ≤ 2*‖w‖ ∧ ‖x‖^2 ≤ ‖w‖^2 + (η*‖x‖)^2/4 := by
  have h := dist_triangle x w 0
  rw [dist_zero_right,dist_zero_right] at h
  have y : ‖x‖ ≤ 2*‖w‖ := by
    linarith only [h,d,p,mul_le_mul_of_nonneg_right (pow_le_one₀ t.le l (n:=2)) p.le]
  refine ⟨y,?_⟩
  have b : ‖x‖-‖w‖ ≤ (η^2/16)*‖w‖ := by linarith only [h,d]
  have u : ‖x‖+‖w‖ ≤ 3*‖w‖ := by linarith only [y]
  have k := mul_le_mul b u (by positivity) (by positivity)
  linarith only [k,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le q 2) (sq_nonneg η),
    sq_nonneg (η*‖w‖)]

public lemma close (t : 0 < η) (l : η ≤ 1) (p : 0 < ‖w‖)
    (q : ‖w‖ ≤ ‖x‖) (d : dist x w ≤ (η^2/16)*‖w‖)
    (b : dist y x < η*‖x‖) : dist y w < 3*η*‖w‖ := by
  have h := (expand t l p q d).1
  linarith only [d,b,dist_triangle y x w,mul_le_mul_of_nonneg_left h t.le,
    mul_le_mul_of_nonneg_right (show η^2 ≤ η by nlinarith only [t,l]) p.le,
    mul_pos t p]

end Cluster

public theorem Missing.cluster_step (a : Missing c) (s : InfiniteReturns c)
    (e : 0 < ε) (t : 0 < K) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ {n w}, 0 < ‖w‖ → ‖w‖ < δ →
      ‖w‖ ≤ ‖critical n c‖ → dist (critical n c) w ≤ η*‖w‖ →
      (∀ k ≤ n, size c k ≤ ‖w‖ → ‖dyn c (n+1)‖ ≤ K*‖dyn c k‖) →
      ∃ j < n, ‖w‖ < ‖critical j c‖ ∧ dist (critical j c) w < ε*‖w‖ ∧
        K * ‖dyn c (j+1)‖ < ‖dyn c (n+1)‖ := by
  let α := min (ε/3) 1
  have h : 0 < α := by unfold α;positivity
  have l : α ≤ 1 := min_le_right _ _
  obtain ⟨δ,d,b⟩ := a.directed_drop s h l t
  refine ⟨δ/2,α^2/16,by positivity,by positivity,?_⟩
  intro n w p q u z v
  obtain ⟨E,H⟩ := Cluster.expand h l p u z
  obtain ⟨j,y,J,X,D⟩ := b p (E.trans_lt (by linarith only [q])) E H v (by linarith only [u,p])
  refine ⟨j,y,J,(Cluster.close h l p u z X).trans_le ?_,D⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [show α ≤ ε/3 from min_le_left _ _]) p.le

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
