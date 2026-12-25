module

public import MandelbrotArea.SurgeryHarnack
public import MandelbrotArea.RimReturnPlaneOmit
public import MandelbrotArea.HolomorphicMotion
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log

/-!
# A finite weighted Harnack estimate for holomorphic motions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {h : ℂ → ℂ → ℂ} {ι : Type}

private lemma growth_one (p : 0 < R) (w : y ∈ closedBall c (R/2))
    (a : AnalyticOnNhd ℂ f (ball c R))
    (n : (∀ t ∈ ball c R, f t ≠ 0) ∨ (∀ t ∈ ball c R, f t = 0)) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball c R) ∧ (g y).re = 0 ∧
      ∀ t ∈ ball c R, ∀ A : ℝ, A * ‖f y‖^2 + (g t).re ≤ Real.exp A * ‖f t‖^2 := by
  have m : y ∈ ball c R := closedBall_subset_ball (by linarith) w
  rcases n with h|h
  · obtain ⟨G,b,_,e⟩ := a.exists_log h
    let g := fun z ↦ ((‖f y‖^2:ℝ):ℂ) * (2*(G z - G y))
    have r (z) : (g z).re = ‖f y‖^2 * (2*((G z).re-(G y).re)) := by
      unfold g
      rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
      simp [Complex.mul_re]
    refine ⟨g,fun z l ↦ analyticAt_const.mul (analyticAt_const.mul
      ((b z l).sub analyticAt_const)),by rw [r];ring,fun t l A ↦ ?_⟩
    rw [r,mul_comm A,← mul_add,e t l,e y m,Complex.norm_exp,Complex.norm_exp,
      ← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
    apply le_trans (b:=Real.exp (2*(G y).re)*Real.exp (A+2*((G t).re-(G y).re)))
    · norm_num
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le
    rw [← Real.exp_add]
    norm_num
    linarith
  exact ⟨fun _ ↦ 0,analyticOnNhd_const,rfl,fun t l A ↦ by simp [h t l,h y m]⟩

/-- A finite family of nonvanishing holomorphic functions (also
allowing identically zero functions) with bounded total squared norm
cannot concentrate positive mass on one slice when its total mass at
the center tends to zero. The parameter A is completely free. -/
public theorem weight_transfer (p : 0 < R) (w : y ∈ closedBall c (R/2))
    (s : Finset ι) (F : ι → ℂ → ℂ)
    (a : ∀ i, AnalyticOnNhd ℂ (F i) (ball c R))
    (n : ∀ i, (∀ t ∈ ball c R, F i t ≠ 0) ∨ (∀ t ∈ ball c R, F i t = 0))
    (b : ∀ t ∈ ball c R, (∑ i ∈ s, ‖F i t‖^2) ≤ L) (A : ℝ) :
    A * (∑ i ∈ s, ‖F i y‖^2) ≤ 2*(L+1) + Real.exp A * ∑ i ∈ s, ‖F i c‖^2 := by
  choose g u v d using fun i ↦ growth_one p w (a i) (n i)
  let H := fun t ↦ ((L+1:ℝ):ℂ) - ∑ i ∈ s, g i t
  have h : AnalyticOnNhd ℂ H (ball c R) :=
    analyticOnNhd_const.sub (s.analyticOnNhd_fun_sum fun i _ ↦ u i)
  have e (t) : (H t).re = L+1 - ∑ i ∈ s, (g i t).re := by
    unfold H
    rw [Complex.sub_re,Complex.ofReal_re,Complex.re_sum]
  have l (t) (m : t ∈ ball c R) (A : ℝ) :
      A * (∑ i ∈ s, ‖F i y‖^2) + ∑ i ∈ s, (g i t).re ≤
        Real.exp A * ∑ i ∈ s, ‖F i t‖^2 := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ d i t m A
  have j (t) (m : t ∈ ball c R) : 0 < (H t).re := by
    rw [e]
    have h₀ := l t m 0
    rw [zero_mul,zero_add,Real.exp_zero,one_mul] at h₀
    linarith [b t m]
  have k := Surgery.Terminal.half_plane p (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) h j (y:=y) (by rw [one_div,inv_mul_eq_div]; exact w)
  rw [e,e,Finset.sum_eq_zero (fun i _ ↦ v i),sub_zero] at k
  linarith only [k,l c (mem_ball_self p) A]

end
end MandelbrotArea.Periods.Parapuzzle
