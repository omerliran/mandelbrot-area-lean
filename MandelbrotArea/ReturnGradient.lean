module

public import MandelbrotArea.BasinVariation
public import MandelbrotArea.UniformJet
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform curvature and injectivity near the center

Differentiate along a radius to integrate the third-order estimate.
The exact second jet saves one power of the radius.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

variable {a : ↑centers}

public lemma second_center (a : ↑centers) :
    ‖deriv (deriv (J (index a))) a.val‖ ≤ 5 * unitScale a ^ 2 := by
  have p := scale_pos a
  have h := parameter_le (index_spec a).1 (index_spec a).2
  have t := norm_sub_le
    (deriv (deriv (J (index a))) a.val / centerDerivative a.val (index a)^2 + 1) (1:ℂ)
  rw [add_sub_cancel_right,norm_one,norm_div,norm_pow,← unitScale] at t
  exact (div_le_iff₀ (by positivity)).mp (by linarith)

public lemma second_point (l : dist c a.val * unitScale a ≤ 1/32) :
    ‖deriv (deriv (J (index a))) c‖ ≤
      5 * unitScale a ^ 2 + 704 * unitScale a ^ 3 * dist c a.val := by
  have d : ∀ z ∈ closedBall a.val (dist c a.val),
      ‖deriv (deriv (deriv (J (index a)))) z‖ ≤ 704 * unitScale a ^ 3 :=
    fun _ b ↦ third_local ((mul_le_mul_of_nonneg_right (mem_closedBall.mp b)
      (scale_pos _).le).trans l)
  have t := (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
    (f := deriv (deriv (J (index a))))
    (fun z _ ↦ (analytic _ z).deriv.deriv.differentiableAt) d
    (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl)
  rw [← dist_eq_norm c] at t
  exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans t)).trans
    (add_le_add (second_center _) le_rfl)

public theorem gradient (l : dist c a.val * unitScale a ≤ 1/32) :
    ‖deriv (J (index a)) c - centerDerivative a.val (index a)‖ ≤ unitScale a / 2 := by
  let L := unitScale a
  let x := c-a.val
  let u := fun t : ℝ ↦ a.val + x*t
  let G := fun t ↦ deriv (J (index a)) (u t) - centerDerivative a.val (index a)
  let B := fun t : ℝ ↦ 5*L^2*‖x‖*t + 352*L^3*‖x‖^2*t^2
  have g (t : ℝ) :
      HasDerivAt G (deriv (deriv (J (index a))) (u t) * x) t := by
    have h := (analytic (index a) (u t)).deriv.differentiableAt.hasDerivAt.comp
      (h := fun z : ℂ ↦ a.val + x*z) (t:ℂ)
      (((hasDerivAt_id' (t:ℂ)).const_mul x).const_add a.val)
    rw [mul_one] at h
    exact h.comp_ofReal.sub_const _
  have b (t : ℝ) : HasDerivAt B (5*L^2*‖x‖ + 704*L^3*‖x‖^2*t) t := by
    apply (((hasDerivAt_id' t).const_mul (5*L^2*‖x‖)).add
      (((hasDerivAt_id' t).fun_pow 2).const_mul (352*L^3*‖x‖^2))).congr_deriv
    push_cast
    ring
  have r : ‖x‖ * L ≤ 1/32 := by rwa [dist_eq_norm] at l
  have e := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := G) (B := B)
    (a := 0) (b := 1) (fun t _ ↦ (g t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (g t).hasDerivWithinAt)
    (by simp [G,u,B,first (index_spec a).1]) b
    (by
      intro t ht
      have p : dist (u t) a.val = ‖x‖*t := by
        rw [dist_eq_norm,show u t - a.val = x*t by simp [u],norm_mul,
          Complex.norm_real,Real.norm_of_nonneg ht.1]
      have h : dist (u t) a.val * unitScale a ≤ 1/32 := by
        rw [p]
        exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
          (norm_nonneg _) ht.2.le) (scale_pos _).le).trans r
      have d := second_point h
      rw [p] at d
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right d (norm_nonneg x)).trans_eq (by unfold L; ring))
    (right_mem_Icc.mpr zero_le_one)
  have t : 0 < L := scale_pos a
  have h : B 1 ≤ L/2 := by
    unfold B
    linarith [mul_le_mul_of_nonneg_left r t.le,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) r 2) t.le]
  simpa only [G,u,Complex.ofReal_one,mul_one,show a.val+x=c by unfold x; ring] using e.trans h

end
end MandelbrotArea.Periods.ReturnJet
