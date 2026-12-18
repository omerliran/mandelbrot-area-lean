module

public import MandelbrotArea.BasinTracks
public import MandelbrotArea.NeutralScales
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Disjoint round disks through the entire critical itinerary

For distinct visit indices up to the first full return the limiting
marks are distinct, so the corresponding open disks are disjoint.
All of them lie in the closed disk of radius two.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

variable {i j : ℕ}

public lemma Approaches.bounded (h : Approaches c p q z) (a : c ∈ M)
    (l : ‖p‖ ≤ 2) : ‖z‖ ≤ 2 := by
  by_contra! t
  have m (i : ℕ) : ‖z‖ ≤ ‖(quad c)^[i] z‖ := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [iterate_succ_apply']
      apply ih.trans
      have d := norm_sub_norm_le (((quad c)^[i] z)^2) (-c)
      rw [norm_neg,norm_pow,sub_neg_eq_add] at d
      change ‖(quad c)^[i] z‖ ≤ ‖((quad c)^[i] z)^2 + c‖
      nlinarith [show ‖c‖ ≤ 2 from critical_bound a 0]
  apply t.not_ge
  exact (ge_of_tendsto h.norm (Eventually.of_forall fun i ↦ by rw [← iterate_mul]; exact m _)).trans l

@[expose] public def trackScale (c p : ℂ) (n : ℕ) :=
  (1-‖mulAt c p (n+1)‖)^4/(4*‖dyn c n‖^2)

@[expose] public def region (c p : ℂ) (n i : ℕ) :=
  ball (critical i c) (trackScale c p n * ‖dyn c i‖)

namespace Phase
variable (h : Phase c p n)
include h

public lemma derivative_pos (l : i ≤ n) : 0 < ‖dyn c i‖ :=
  norm_pos_iff.mpr (dyn_before_return fun j u e ↦
    h.excludes j (by omega) (e.symm ▸ h.selected))

public lemma scale_pos : 0 < trackScale c p n := by
  have a := h.derivative_pos le_rfl
  have b := sub_pos.mpr h.multiplier_lt
  unfold trackScale
  positivity

public lemma region_at (l : i ≤ n) (u : z ∈ region c p n i) :
    Approaches c (point c p (i+1)) (n+1) z := by
  by_contra m
  have a := h.derivative_pos le_rfl
  rw [region,mem_ball,trackScale,div_mul_eq_mul_div,lt_div_iff₀ (by positivity),mul_comm] at u
  exact (h.outside_disk l m).not_gt u

public lemma marked_distinct (t : i < j) (l : j ≤ n) :
    point c p (i+1) ≠ point c p (j+1) := by
  have a : ExactMark c p (n+1) := by
    refine ⟨h.cycle.fix,fun m u v y ↦ ?_⟩
    have d := (show IsPeriodicPt (quad c) m p from y).minimalPeriod_dvd
    rw [layer_minimal h.exact_period h.cycle] at d
    exact v.not_ge (Nat.le_of_dvd u d)
  intro e
  have y := congrArg ((quad c)^[n]) e
  unfold point at y
  rw [← iterate_add_apply,← iterate_add_apply,show n+(i+1)=i+(n+1) by omega,
    show n+(j+1)=j+(n+1) by omega,iterate_add_apply _ i,iterate_add_apply _ j,h.cycle.fix] at y
  exact a.distinct t (by omega) y

public lemma disjoint (t : i < j) (l : j ≤ n) : Disjoint (region c p n i) (region c p n j) :=
  disjoint_left.mpr fun _ u v ↦ h.marked_distinct t l
    (tendsto_nhds_unique (h.region_at (by omega) u) (h.region_at l v))

public lemma inside (l : i ≤ n) : region c p n i ⊆ closedBall (0:ℂ) 2 := by
  have a : IsPeriodicPt (quad c) (n+1) p := h.cycle.fix
  exact fun _ t ↦ mem_closedBall_zero_iff.mpr ((h.region_at l t).bounded h.cycle.mem
    (NeutralCycle.bounded h.cycle.mem h.cycle.pos (a.apply_iterate _)))

public theorem pairwise (t : i < j) (l : j ≤ n) :
    (1-‖mulAt c p (n+1)‖)^4 * (‖dyn c i‖ + ‖dyn c j‖) ≤
      4*‖dyn c n‖^2 * dist (critical i c) (critical j c) := by
  have s := (disjoint_ball_ball_iff
    (mul_pos h.scale_pos (h.derivative_pos (t.le.trans l)))
    (mul_pos h.scale_pos (h.derivative_pos l))).mp (h.disjoint t l)
  have a := h.derivative_pos le_rfl
  rwa [← mul_add,trackScale,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (dist _ _)] at s

end Phase

end
end MandelbrotArea.Periods.ReturnJet
