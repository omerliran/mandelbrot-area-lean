module

public import MandelbrotArea.SurgeryTailMean
import Mathlib.Analysis.Complex.MeanValue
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
# From contour control to a whole tube in the parameter plane
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

/-- A circle L¹ bound controls an analytic map anywhere on a smaller disk. -/
public lemma cauchy_inside (u : AnalyticOnNhd ℂ f (closedBall 0 1))
    (q : ‖w‖ ≤ r) (v : r < 1) :
    ‖f w‖ ≤ (1/(1-r)) * Real.circleAverage (fun z ↦ ‖f z‖) 0 1 := by
  have d : w ∈ ball (0:ℂ) |(1:ℝ)| := mem_ball_zero_iff.mpr (by
    rw [abs_one]; exact q.trans_lt v)
  have a : DiffContOnCl ℂ f (ball 0 |(1:ℝ)|) := by
    rw [abs_one]
    exact (u.mono closure_ball_subset_closedBall).differentiableOn.diffContOnCl
  let G := fun z ↦ ((z-(0:ℂ))/(z-w)) • f z
  have p : ContinuousOn f (sphere 0 1) := u.continuousOn.mono sphere_subset_closedBall
  have cm : ContinuousOn (fun z ↦ (z-(0:ℂ))/(z-w)) (sphere 0 1) := by
    apply (continuousOn_id.sub continuousOn_const).div
      (continuousOn_id.sub continuousOn_const)
    intro z h
    change z-w ≠ 0
    rintro l
    rw [sub_eq_zero.mp l,mem_sphere,dist_zero_right] at h
    exact (q.trans_lt v).ne h
  have y : ContinuousOn G (sphere 0 1) := cm.smul p
  have g : Real.circleAverage G 0 1 = f w := a.circleAverage_smul_div d
  rw [← g]
  refine Real.norm_circleAverage_le_circleAverage_norm.trans ?_
  have t : Real.circleAverage (fun z ↦ (1/(1-r))*‖f z‖) 0 1 =
      (1/(1-r)) * Real.circleAverage (fun z ↦ ‖f z‖) 0 1 :=
    Real.circleAverage_fun_smul (f:=fun z ↦ ‖f z‖) (a:=(1:ℝ)/(1-r))
  rw [← t]
  apply Real.circleAverage_mono (y.norm.circleIntegrable zero_le_one)
    ((continuousOn_const.mul p.norm).circleIntegrable zero_le_one)
  intro z m
  have e : ‖z‖ = 1 := by simpa using m
  change ‖G z‖ ≤ _
  unfold G
  rw [norm_smul,norm_div,sub_zero,e]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (sub_pos.mpr v)
    (by linarith only [e,q,norm_sub_norm_le z w])) (norm_nonneg _)

/-- The scale of the centered parameter map relative to a second mark. -/
public lemma chart_slope (u : AnalyticOnNhd ℂ f (ball 0 1)) (d : InjOn f (ball 0 1))
    (q : ‖w‖ ≤ s) (v : s < 1) :
    (1-s)^2 * dist (f w) (f 0) ≤ ‖deriv f 0‖ := by
  have l := q.trans_lt v
  have a := (le_div_iff₀ (pow_pos (sub_pos.mpr l) 2)).mp (Univalent.growth u d l)
  rw [dist_eq_norm,mul_comm]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_pos.mpr v).le (sub_le_sub_left q 1) _) (norm_nonneg _)).trans
    (a.trans (mul_le_of_le_one_right (norm_nonneg _) l.le))

@[expose] public def thickness (s : ℝ) := ((1-s)/2 * ((1-s)*(1-s)^2))/32

public lemma thickness_pos (v : s < 1) : 0 < thickness s := by
  have y := sub_pos.mpr v
  unfold thickness
  positivity

/-- The parameter-plane image of the smaller disk has room on every
side of the entire path joining the two marks. -/
public lemma chart_thick (u : AnalyticOnNhd ℂ f (ball 0 1)) (d : InjOn f (ball 0 1))
    (q : ‖w‖ ≤ s) (e : ‖z‖ ≤ s) (v : s < 1) :
    ball (f z) (thickness s * dist (f w) (f 0)) ⊆ f '' ball 0 ((1+s)/2) := by
  have a : ball z ((1-s)/2) ⊆ ball (0:ℂ) ((1+s)/2) := by
    apply ball_subset_ball'
    rw [dist_zero_right]
    linarith only [e]
  have b := a.trans (ball_subset_ball (show (1+s)/2 ≤ 1 by linarith))
  have p := sub_pos.mpr v
  have k : (1-s)*((1-s)^2 * dist (f w) (f 0)) ≤ 8*‖deriv f z‖ :=
    (mul_le_mul (sub_le_sub_left e 1) (chart_slope u d q v) (by positivity)
      (by linarith)).trans (Univalent.reverse_growth u d (e.trans_lt v)).2
  refine (ball_subset_ball ?_).trans
    ((koebe_quarter' (u.mono b) (d.mono b)).trans (image_mono a))
  unfold thickness
  linarith only [mul_le_mul_of_nonneg_left k p.le]

end
end MandelbrotArea.Periods.Surgery
