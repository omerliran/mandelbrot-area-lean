module

public import MandelbrotArea.SurgeryOneBranchSpread
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A bounded function with the later collisions as zeros
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OneBranch

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity


public theorem Stage.profile (U₀ : Stage c H m δ) (s : c ∉ attracting) (e : 0 < δ)
    (h : i < m) (y : Pull c ((1+δ)*dist c (central H).val) i g)
    (t : ∀ x ∈ closedBall c ((1+δ/2)*dist c (central H).val),
        dist (critical (period H) x) x ≤ C*dist (g x) x) :
    ∃ F, AnalyticOnNhd ℂ F (closedBall c ((1+δ/2)*dist c (central H).val)) ∧
      (∀ x ∈ sphere c ((1+δ/2)*dist c (central H).val), ‖F x‖ ≤ 1+C) ∧
      Omits F c (dist c (central H).val/2) ∧ F (central H).val = 1 ∧
      (∀ x, critical (period H) x = g x → x ∈ ball c ((1+δ)*dist c (central H).val) →
        F x = 0) ∧ F c*(g c-c) = g c-critical (period H) c := by
  let F := fun x ↦ 1 - (critical (period H) x - x)/(g x-x)
  let d := dist c (central H).val
  have p : 0 < d := center_dist_pos s _
  have D : d < (1+δ/2)*d := lt_mul_of_one_lt_left p (by linarith only [e])
  have b : closedBall c ((1+δ/2)*d) ⊆ ball c ((1+δ)*d) :=
    closedBall_subset_ball (by linarith only [mul_pos e p])
  have r := (ball_subset_ball (by linarith only [p,D] : d/2 ≤ (1+δ/2)*d)).trans (ball_subset_closedBall.trans b)
  have k : AnalyticOnNhd ℂ F (ball c ((1+δ)*d)) := by
    intro x j
    exact analyticAt_const.sub ((((critical_entire _).analyticAt x).sub analyticAt_id).div
      ((y.ana x j).sub analyticAt_id) (U₀.nz h y j))
  refine ⟨F,k.mono b,?_,⟨k.mono r,?_,?_⟩,?_,?_,?_⟩
  · intro x v
    have l := sphere_subset_closedBall v
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_div,add_le_add_iff_left,div_le_iff₀
      (norm_pos_iff.mpr (U₀.nz h y (b l))),← dist_eq_norm,← dist_eq_norm]
    exact t x l
  · intro x v l
    have j := (div_eq_one_iff_eq (U₀.nz h y (r v))).mp (sub_eq_zero.mp l).symm
    exact U₀.gap e h y v (sub_left_inj.mp j)
  · intro x v l
    have j : critical (period H) x-x = 0 := (div_eq_zero_iff.mp
      (sub_eq_self.mp l)).resolve_right (U₀.nz h y (r v))
    have n := Nat.sub_add_cancel (period_pos H)
    have y := U₀.central_free _ v _ (by omega : period H-1 < period H+m)
    rw [← n,critical_eq,iterate_succ_apply',quad,add_sub_cancel_right,← critical_eq] at j
    exact pow_ne_zero 2 y j
  · unfold F
    have j : critical (period H) (central H).val = (central H).val := by
      rw [← Nat.sub_add_cancel (period_pos H),critical_eq,iterate_succ_apply',quad,
        ← critical_eq,(central_hit H).hit,zero_pow (by decide : 2 ≠ 0),zero_add]
    rw [j,sub_self,zero_div,sub_zero]
  · intro x l v
    unfold F
    rw [l,div_self (U₀.nz h y v),sub_self]
  unfold F
  rw [sub_mul,one_mul,div_mul_cancel₀ _ (U₀.nz h y (r (mem_ball_self (half_pos p))))]
  ring

end OneBranch

end
end MandelbrotArea.Periods.Surgery
