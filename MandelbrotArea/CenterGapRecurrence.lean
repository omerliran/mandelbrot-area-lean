module

public import MandelbrotArea.CenterGapBranch
public import MandelbrotArea.RimReturnGapPowerContactCompact
public import MandelbrotArea.BackwardTransport
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A near-identity return from finite packing of pullbacks
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.CenterGap
noncomputable section

open MandelbrotArea.Univalent Renorm
variable {c x y z a b u v w μ : ℂ} {D L M R r t s ε δ : ℝ} {n k m p q i j : ℕ}
  {B X : Set ℂ} {f g F G : ℂ → ℂ}

open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power
open Renorm.Expansion

/-- There is a uniform threshold on the multiplier below which some return
acts almost as the identity on a fixed fraction of the empty disk. The
return time can depend on the marked point. All the inverse maps are
obtained by cutting the same deepest pullback. -/
public theorem near_identity (ep : 0 < ε) :
    ∃ N : ℕ, ∀ {c a : ℂ} {R : ℝ} {p : ℕ}, 0 < R → misses c a R →
      (quad c)^[p] a = a → 1 ≤ ‖mulAt c a p‖ → ‖mulAt c a p‖ ^ N ≤ 2 →
      ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ ∀ z ∈ ball a (R/16),
        dist ((quad c)^[p*k] z) z ≤ ε * R := by
  obtain ⟨N,pack⟩ := Contact.finite (δ := 1/2) (by norm_num) (by norm_num) ep
  refine ⟨N,?_⟩
  intro c a R p rp away fix lo hi
  obtain ⟨g,b,base⟩ := pullback rp away (show (quad c)^[p*N] a = a by
    rw [iterate_mul]; exact iterate_fixed fix N)
  let J (i : Fin (N+1)) := (quad c)^[p*(N-i.val)] ∘ g
  have cut (i : Fin (N+1)) : Pullback c a (p*i.val) R (J i) := by
    unfold J
    rw [Nat.mul_sub]
    exact Backward.through b (Nat.mul_le_mul_left p (Nat.le_of_lt_succ i.isLt))
  have center (i : Fin (N+1)) : J i 0 = a := by
    unfold J
    rw [comp_apply,base,iterate_mul]
    exact iterate_fixed fix _
  have bounds (i : Fin (N+1)) :
      R ≤ 2 * ‖deriv (J i) 0‖ ∧ ‖deriv (J i) 0‖ ≤ R := by
    have s := (cut i).slope Charts.center_mem
    rw [center,NeutralCycle.weight_pow (show point c a p = a from fix),norm_pow] at s
    have u := (pow_le_pow_right₀ lo (Nat.le_of_lt_succ i.isLt)).trans hi
    have l : 1 ≤ ‖mulAt c a p‖ ^ i.val := one_le_pow₀ lo
    have d := norm_nonneg (deriv (J i) 0)
    exact ⟨s.symm.trans_le (mul_le_mul_of_nonneg_right u d),
      (le_mul_of_one_le_left d l).trans_eq s⟩
  have mk (i : Fin (N+1)) : Contact.Mark (J i) a R := by
    obtain ⟨l,u⟩ := bounds i
    exact ⟨(cut i).ana,(cut i).inj,0,by norm_num,center i,by linarith,by linarith⟩
  obtain ⟨i,j,ne,close⟩ := pack (by rw [Fintype.card_fin]; omega) rp mk
  have ordered (i j : Fin (N+1)) (lt : i < j)
      (v : ∀ t ∈ closedBall (0 : ℂ) (1-1/2), dist (J i t) (J j t) ≤ ε*R) :
      ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ ∀ z ∈ ball a (R/16),
        dist ((quad c)^[p*k] z) z ≤ ε * R := by
    have ij : i.val < j.val := lt
    refine ⟨j.val-i.val,Nat.sub_pos_of_lt ij,by omega,?_⟩
    have sub : ball (0 : ℂ) (1/2) ⊆ disk := ball_subset_ball (by norm_num)
    have cover := koebe_quarter' ((cut j).ana.mono sub) ((cut j).inj.mono sub)
    rw [center] at cover
    intro z hz
    obtain ⟨t,ht,rfl⟩ := cover (mem_ball.mpr (show dist z a < 1/2 * ‖deriv (J j) 0‖ / 4 by
      linarith only [mem_ball.mp hz,(bounds j).1]))
    have relation : (quad c)^[p*(j.val-i.val)] (J j t) = J i t := by
      unfold J
      rw [comp_apply,comp_apply,← iterate_add_apply,← Nat.mul_add,
        show j.val-i.val+(N-j.val) = N-i.val by omega]
    rw [relation]
    exact v t (mem_closedBall.mpr (by linarith only [mem_ball.mp ht]))
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ordered i j lt close
  · exact ordered j i gt (fun t ht ↦ (dist_comm _ _).trans_le (close t ht))

end
end MandelbrotArea.Periods.CenterGap
