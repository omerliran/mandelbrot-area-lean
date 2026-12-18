module

public import MandelbrotArea.InfiniteTransfer
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Extracting moments from the exterior annulus

After inverting the variable the Cauchy transform extends across
zero. Its value at zero gives the total mass. Multiplication by
the coordinate preserves vanishing, so all moments vanish.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

public structure Silent (x b : ℕ → ℂ) : Prop where
  small : ∀ i, ‖x i‖ ≤ 2
  finite : Summable b
  annul : ∀ w, 3 < ‖w‖ → ‖w‖ < 4 → transform x b w = 0

namespace Silent
variable (h : Silent x b)
include h

public theorem mass : HasSum b 0 := by
  let F (i : ℕ) (z : ℂ) := b i / (1-z*x i)
  let G (z : ℂ) := ∑' i, F i z
  let U := ball (0:ℂ) (1/3)
  have k (i : ℕ) (z : ℂ) (v : z ∈ U) : 1/3 ≤ ‖1-z*x i‖ := by
    have l := norm_sub_norm_le (1:ℂ) (z*x i)
    rw [norm_one,norm_mul] at l
    nlinarith [h.small i,mem_ball_zero_iff.mp v,norm_nonneg (x i)]
  have t : AnalyticOnNhd ℂ G U := by
    refine (Complex.differentiableOn_tsum_of_summable_norm (F:=F)
      (h.finite.norm.div_const (1/3)) ?_ isOpen_ball ?_).analyticOnNhd isOpen_ball
    · intro i z hz
      apply DifferentiableAt.differentiableWithinAt
      have ne : 1-z*x i ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (k i z hz))
      unfold F
      fun_prop (disch := assumption)
    · intro i z v
      unfold F
      rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (k i z v)
  let y : ℂ := ((2/7:ℝ) : ℂ)
  have ny : ‖y‖ = 2/7 := Complex.norm_of_nonneg (by norm_num)
  have u : y ∈ U := mem_ball_zero_iff.mpr (by rw [ny]; norm_num)
  have v : G =ᶠ[𝓝 y] 0 := by
    filter_upwards [continuousAt_id.norm.eventually
      (Ioo_mem_nhds (show 1/4 < ‖y‖ by rw [ny]; norm_num)
        (show ‖y‖ < 1/3 by rw [ny]; norm_num))] with z hz
    obtain ⟨l,r⟩ : 1/4 < ‖z‖ ∧ ‖z‖ < 1/3 := hz
    have p : 0 < ‖z‖ := by linarith
    have ne := norm_pos_iff.mp p
    have e := h.annul z⁻¹ (by rw [norm_inv,lt_inv_comm₀ (by norm_num) p]; linarith)
      (by rw [norm_inv,inv_lt_comm₀ p (by norm_num)]; linarith)
    change (∑' i, F i z) = 0
    apply mul_left_cancel₀ ne
    rw [mul_zero,← e,transform,← tsum_mul_left]
    apply tsum_congr
    intro i
    unfold F
    rw [show z⁻¹ - x i = (1-z*x i)/z by field_simp,div_div_eq_mul_div]
    ring
  have eq := t.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected u v (mem_ball_self (by norm_num) : (0:ℂ) ∈ U)
  change G 0 = 0 at eq
  have e : ∑' i, b i = 0 := by simpa only [G,F,zero_mul,sub_zero,div_one] using eq
  rw [← e]; exact h.finite.hasSum

public theorem shift : Silent x (fun i ↦ b i*x i) := by
  have s : Summable (fun i ↦ b i*x i) := by
    apply Summable.of_norm_bounded (h.finite.norm.mul_right 2)
    intro i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h.small i) (norm_nonneg _)
  refine ⟨h.small,s,fun w l u ↦ ?_⟩
  have k (i) : 1 ≤ ‖w-x i‖ := by linarith [norm_sub_norm_le w (x i),h.small i]
  have m : Summable (fun i ↦ b i/(w-x i)) := by
    apply Summable.of_norm_bounded h.finite.norm
    intro i
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (k i)
  have e := ((m.hasSum.mul_left w).sub h.mass)
  rw [show (∑' i, b i/(w-x i)) = 0 from h.annul w l u,mul_zero,sub_zero] at e
  apply HasSum.tsum_eq
  apply e.congr_fun
  intro i
  have t : w-x i ≠ 0 := norm_pos_iff.mp (by linarith [k i])
  field_simp
  ring

public theorem moments (n : ℕ) : HasSum (fun i ↦ b i*(x i)^n) 0 := by
  induction n generalizing b with
  | zero => simpa using h.mass
  | succ n ih =>
    simpa only [pow_succ',mul_assoc] using ih h.shift

end Silent

end
end MandelbrotArea.Periods.SummableOrbit
