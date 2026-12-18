module

public import MandelbrotArea.PeriodCosts
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reaching a parameter through a small multiplier disk

The continuation can fold outside the unit disk. A bound on the outer
circle suffices. Inside we use the actual component area, so there is
no comparison between area and squared conformal radius in the wrong
direction.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace Dirichlet

@[expose] public def g (U : ↑components) := (inverseBranch (central U)).g

variable {U : ↑components} {w z c : ℂ} {s : ℝ} {N : ℕ}

public theorem image (U : ↑components) : g U '' ball 0 1 = U.val := by
  apply (inverseBranch _).onto (center_in U)
  rw [index,central_spec,Nat.sub_add_cancel (period_pos U)]

public lemma point (U : ↑components) (h : ‖z‖ < 1) :
    dist (g U z) (central U).val ^ 2 * π ≤ volume.real U.val * (-Real.log (1-‖z‖^2)) := by
  let a := inverseBranch (central U)
  have b : a.g '' ball 0 1 = U.val := image U
  have d := growth a.analytic a.injective (by
    rw [b]; exact measure_ne_top_of_subset (component_sub _) Interior.finite_M)
    (mem_ball_zero_iff.mpr h)
  rw [a.center,b] at d
  exact d

public lemma point_budget (U : ↑components) (p : 0 < s) (h : ‖z‖ ≤ 1-s) :
    dist (g U z) (central U).val^2 * π ≤ volume.real U.val * (-Real.log s) := by
  have l : ‖z‖ < 1 := by linarith
  have r : s ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  exact (point U l).trans (mul_le_mul_of_nonneg_left
    (neg_le_neg (Real.log_le_log p r)) measureReal_nonneg)

end Dirichlet

/-- A local analytic extension around w, normalized so that the open
unit disk remains inside the multiplier disk. -/
public structure Access (U : ↑components) (w : ℂ) (s : ℝ) (F : ℂ → ℂ) : Prop where
  pos : 0 < s
  interior : ‖w‖ + s ≤ 1
  analytic : AnalyticOnNhd ℂ F (closedBall 0 2)
  agrees : ∀ z, ‖z‖ < 1 → F z = Dirichlet.g U (w+s*z)
  outer : ∀ z, ‖z‖ = 2 → ‖F z‖ ≤ 6

namespace Access
open Dirichlet
variable {U : ↑components} {w z c : ℂ} {s : ℝ} {N : ℕ} {F : ℂ → ℂ}

@[expose] public def price (s : ℝ) (N : ℕ) := 1+Real.log (2*N)-Real.log s

public lemma base (u : s ≤ 1) (p : 0 < s) (n : 0 < N) : 1 ≤ price s N := by
  have b : (1:ℝ) ≤ N := by exact_mod_cast n
  unfold price
  linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*N),Real.log_nonpos p.le u]

variable (h : Access U w s F)
include h

public lemma le : s ≤ 1 := by linarith [norm_nonneg w,h.interior]

public lemma inner (n : 0 < N) (l : ‖z‖ ≤ 1-1/(2*(N:ℝ))) :
    dist (F z) (central U).val^2 * π ≤ volume.real U.val * price s N := by
  have t := h.pos
  have x : 0 < 1/(2*(N:ℝ)) := by positivity
  rw [h.agrees _ (by linarith)]
  have b := norm_add_le w ((s:ℂ)*z)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg t.le] at b
  have k : ‖w+s*z‖ ≤ 1-s/(2*(N:ℝ)) := by
    rw [show s/(2*(N:ℝ)) = s*(1/(2*(N:ℝ))) by rw [← mul_div_assoc,mul_one]]
    linarith [mul_le_mul_of_nonneg_left l t.le,h.interior]
  refine (point_budget U (by positivity) k).trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
  rw [price,Real.log_div t.ne' (by positivity)]
  linarith

public lemma external (v : 8*jac U ≤ 2^N) (l : ‖z‖ = 2) :
    dist (F z) (central U).val ≤ √(volume.real U.val/π)*2^N := by
  have b : dist (F z) (central U).val ≤ 8 := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [h.outer z l,center_norm U])
  have j := jac_pos U
  have a : 1 / jac U ≤ √(volume.real U.val/π) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,div_le_div_iff₀ (by positivity) Real.pi_pos]
    linarith [(center_estimate U).2]
  have m := mul_le_mul a v (by positivity) (by positivity)
  exact b.trans ((show 8 = 1/jac U*(8*jac U) by field_simp).trans_le m)

public theorem estimate (n : 0 < N) (v : 8*jac U ≤ 2^N)
    (b : ‖z‖ ≤ 1+1/(2*(N:ℝ))) :
    dist (F z) (central U).val^2 * π ≤ 16 * price s N * volume.real U.val := by
  have p := base h.le h.pos n
  have y : 0 < price s N := zero_lt_one.trans_le p
  let r := volume.real U.val * price s N / π
  have t : 0 ≤ r := by unfold r; positivity
  have f : AnalyticOnNhd ℂ (fun u ↦ F u-(central U).val) (closedBall 0 2) :=
    fun _ l ↦ (h.analytic _ l).sub analyticAt_const
  have e := Dirichlet.propagate (A := √r) n (Real.sqrt_nonneg _) f (by
    intro u l
    rw [← dist_eq_norm]
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ Real.pi_pos).mpr (h.inner n l))) (by
    intro u l
    rw [← dist_eq_norm]
    refine (h.external v l).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ Real.pi_pos.le)) (by positivity))
    exact le_mul_of_one_le_right measureReal_nonneg p) b
  rw [← dist_eq_norm] at e
  have k := pow_le_pow_left₀ dist_nonneg e 2
  rw [mul_pow,Real.sq_sqrt t] at k
  unfold r at k
  rw [← mul_div_assoc,le_div_iff₀ Real.pi_pos] at k
  linarith

end Access

end
end MandelbrotArea.Periods
