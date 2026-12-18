module

public import MandelbrotArea.RescaleMarginLower
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# A backward estimate after a fixed gain in parameter space
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Schottky Contacts
namespace Margins
variable {D H G T M α β η : ℝ}

public lemma lower_after_gain (s : c ∈ exceptional) (p : 0 < δ) (m : ℕ) :
    ∃ ε K : ℝ, 0 < ε ∧ 1 ≤ K ∧ ∀ {n : ℕ}, 2 ≤ n → m < n →
      δ ≤ gain c n → proximity c n ≤ (1+ε)*proximity c (n+(m+1)) →
        1 ≤ K * ‖critical (n+(m+1)) c‖ := by
  let η := δ/2
  have v : 0 < η := half_pos p
  obtain ⟨B,b,U⟩ := after_bound s v (m+1)
  obtain ⟨α,w,Y⟩ := fixed_lower s p m
  let β := min 1 (min (η/2) (η*α/(4*B)))
  have o : 0 < β := lt_min one_pos (lt_min (half_pos v) (by positivity))
  have j : β ≤ 1 := min_le_left _ _
  have q : β < η :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self v)
  have G : 4*B*β ≤ η*α := (le_div_iff₀' (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨β/2,Punctures.cost (4/β) (max 1 (2*(B+1)/α)),half_pos o,
    cost_one (le_max_left _ _) _,?_⟩
  intro n h l g r
  obtain ⟨E,H⟩ := gap_at_gain s.2 (p.trans_le g)
  have L := (H.weaken g).2
  rw [E,Nat.add_sub_cancel] at L
  let a := (central (closest c n)).val
  have t : critical n a = 0 := by
    have y := (central_hit (closest c n)).hit
    rwa [E,Nat.add_sub_cancel] at y
  have C : critical (n+(m+1)) a = critical m a := by
    rw [show n+(m+1) = n+1+m by omega,← stage]
    rw [show critical (n+1) a = a by simp [critical,t],← critical_eq]
  have z := proximity_pos s.2 n
  have F : clear c ((1+2*η)*proximity c n) n := by
    rw [show 2*η = δ by unfold η;ring]
    exact L
  have M := U h z F
  have A : AnalyticOnNhd ℂ (critical (n+(m+1))) univ :=
    fun t _ ↦ (critical_entire _).analyticAt t
  obtain ⟨x,X,V⟩ := inward z (dist_comm a c) v (A.mono (subset_univ _)) M
    ((Y l g).trans_eq (congrArg norm C.symm)) o j q G
  have k : proximity c n ≤ (1+η)*proximity c n := by linarith only [mul_pos v z]
  exact (show 1 ≤ B+1 by linarith).trans (from_inside b z o j w r
    (A.mono (subset_univ _)) (fun z j ↦ M z (ball_subset_ball k j))
    (fun y t ↦ gap_clear c _ y t _ (Nat.lt_succ_self _)) X V)

end Margins

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
