module

public import MandelbrotArea.TentIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An elementary antiderivative of one tent

The squared positive part is differentiable even at the origin.
Its second finite difference gives the cumulative mass on a unit
interval.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.ArithmeticTerm
noncomputable section

@[expose] public def hinge (x : ℝ) := max 0 x * max 0 x

@[expose] public def transition (x : ℝ) :=
  (hinge (4*x-1) - 2*hinge (4*x-2) + hinge (4*x-3)) / 2

public theorem Elementary.hinge_of {f} (p : Elementary f) :
    Elementary (fun x ↦ hinge (f x)) :=
  (zero.sup p).mul (zero.sup p)

public theorem transition_elementary : Elementary transition := by
  open Elementary in
    have t := four.mul input
    exact (((t.sub one).hinge_of.sub (two.mul (t.sub two).hinge_of)).add
      (t.sub (show Elementary (fun _ ↦ 3) from (two.add one).congr (fun _ ↦ by norm_num))).hinge_of).div
      two (by intro; norm_num)

private theorem hinge_deriv (x : ℝ) : HasDerivAt hinge (2*max 0 x) x := by
  rcases lt_trichotomy x 0 with p|rfl|p
  · rw [max_eq_left p.le,mul_zero]
    apply (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds p] with y hy
    rw [hinge,max_eq_left (le_of_lt hy),mul_zero]
  · rw [max_self,mul_zero,hasDerivAt_iff_tendsto_slope]
    have a : Continuous (fun y : ℝ ↦ max 0 y) := continuous_const.sup continuous_id'
    have b := (a.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [max_self] at b
    apply b.congr'
    filter_upwards with y
    rw [slope_def_field,hinge,hinge,max_self,mul_zero,sub_zero,sub_zero]
    rcases le_or_gt y 0 with p|p
    · rw [max_eq_left p,mul_zero,zero_div]
    · rw [max_eq_right p.le,mul_div_cancel_right₀ _ p.ne']
  · rw [max_eq_right p.le,two_mul]
    have h := (hasDerivAt_id' x).mul (hasDerivAt_id' x)
    rw [one_mul,mul_one] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds p] with y hy
    rw [hinge,max_eq_right (le_of_lt hy)]
    rfl

public lemma transition_lo {x : ℝ} (p : x ≤ 1/4) : transition x = 0 := by
  unfold transition hinge
  rw [max_eq_left (show 4*x-1 ≤ 0 by linarith),max_eq_left (show 4*x-2 ≤ 0 by linarith),
    max_eq_left (show 4*x-3 ≤ 0 by linarith)]
  ring

public lemma transition_hi {x : ℝ} (p : 3/4 ≤ x) : transition x = 1 := by
  unfold transition hinge
  rw [max_eq_right (show 0 ≤ 4*x-1 by linarith),max_eq_right (show 0 ≤ 4*x-2 by linarith),
    max_eq_right (show 0 ≤ 4*x-3 by linarith)]
  ring

private lemma balance (x : ℝ) :
    (2*max 0 (4*x-1)*4 - 2*(2*max 0 (4*x-2)*4) + 2*max 0 (4*x-3)*4) / 2 =
    4*max 0 (1-4*|x-1/2|) := by
  rcases le_or_gt x (1/2) with p|p
  · rw [abs_of_nonpos (by linarith),max_eq_left (show 4*x-2 ≤ 0 by linarith),
      max_eq_left (show 4*x-3 ≤ 0 by linarith),show 1-4*-(x-1/2)=4*x-1 by ring]
    ring
  rw [abs_of_nonneg (by linarith),max_eq_right (show 0 ≤ 4*x-1 by linarith),
    max_eq_right (show 0 ≤ 4*x-2 by linarith)]
  rcases le_or_gt x (3/4) with q|q
  · rw [max_eq_left (by linarith),max_eq_right (by linarith)]
    ring
  rw [max_eq_right (by linarith),max_eq_left (by linarith)]
  ring

public lemma transition_deriv (n : ℕ) {x : ℝ} (l : 0 ≤ x) (r : x ≤ 1) :
    HasDerivAt transition (weight (n+x)) x := by
  have k (z : ℝ) : HasDerivAt (fun t ↦ hinge (4*t-z)) (2*max 0 (4*x-z)*4) x := by
    have a := ((hasDerivAt_id' x).const_mul 4).sub_const z
    rw [mul_one] at a
    exact (hinge_deriv _).comp x a
  rw [weight_value n l r,← balance]
  exact (((k 1).sub ((k 2).const_mul 2)).add (k 3)).div_const 2

public theorem transition_integral (n : ℕ) {x : ℝ} (l : 0 ≤ x) (r : x ≤ 1) :
    (∫ t in Ioc (n:ℝ) (n+x), weight t) = transition x := by
  have w : Continuous (fun t ↦ weight (n+t)) :=
    weight_elementary.continuous.comp (continuous_const.add continuous_id')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (f := transition) (f' := fun t ↦ weight (n+t)) (fun t ht ↦ by
      rw [uIcc_of_le l] at ht
      exact transition_deriv n ht.1 (ht.2.trans r)) (w.intervalIntegrable _ _)
  rwa [intervalIntegral.integral_comp_add_left,add_zero,
    intervalIntegral.integral_of_le (by linarith),transition_lo (x := 0) (by norm_num),sub_zero] at h

end
end MandelbrotArea.ArithmeticTerm
