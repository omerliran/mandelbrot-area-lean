module

public import MandelbrotArea.PerturbCopyArea
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Sharp two-sided logarithmic distortion on the deformation disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

open scoped ComplexConjugate

public lemma disparity (v w : ℂ) :
    ‖v + conj w‖^2 = ‖v - w‖^2 + 4*v.re*w.re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.add_re,
    Complex.sub_im,Complex.add_im,Complex.conj_re,Complex.conj_im]; ring

public lemma positive_real (a : AnalyticOnNhd ℂ f (ball 0 1))
    (p : ∀ z ∈ ball (0:ℂ) 1, 0 < (f z).re) (l : ‖e‖ < 1) :
    (1-‖e‖)*(f e).re ≤ (1+‖e‖)*(f 0).re ∧
      (1-‖e‖)*(f 0).re ≤ (1+‖e‖)*(f e).re := by
  let g := fun z ↦ (f z-f 0)/(f z+conj (f 0))
  have z := p 0 (mem_ball_self one_pos)
  have b (x) (m : x ∈ ball (0:ℂ) 1) : ‖f x-f 0‖ < ‖f x + conj (f 0)‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),disparity]
    exact lt_add_of_pos_right _ (by have := p x m; positivity)
  have h (x) (m : x ∈ ball (0:ℂ) 1) : 0 < ‖f x+conj (f 0)‖ :=
    (norm_nonneg _).trans_lt (b x m)
  have u : AnalyticOnNhd ℂ g (ball 0 1) := fun x m ↦ ((a x m).sub analyticAt_const).div
    ((a x m).add analyticAt_const) (norm_pos_iff.mp (h x m))
  have t : MapsTo g (ball 0 1) (closedBall 0 1) := by
    intro x m
    unfold g
    rw [mem_closedBall_zero_iff,norm_div]
    exact (div_le_one (h x m)).mpr (b x m).le
  have y := Complex.norm_le_norm_of_mapsTo_ball u.differentiableOn t (by simp [g]) l
  unfold g at y
  rw [norm_div,div_le_iff₀ (h e (mem_ball_zero_iff.mpr l))] at y
  have v := Complex.abs_re_le_norm (f e-f 0)
  rw [Complex.sub_re] at v
  have d : |(f e).re-(f 0).re| ≤ ‖e‖*((f e).re+(f 0).re) := by
    have j := pow_le_pow_left₀ (norm_nonneg _) y 2
    rw [mul_pow,disparity] at j
    have k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) v 2)
      (show 0 ≤ 1-‖e‖^2 by nlinarith [norm_nonneg e])
    apply (sq_le_sq₀ (abs_nonneg _) (by have := p e (mem_ball_zero_iff.mpr l);positivity)).mp
    rw [sq_abs] at k ⊢
    linarith only [j,k]
  rw [abs_le] at d
  constructor <;> linarith only [d]

public lemma log_estimate (a : AnalyticOnNhd ℂ f (ball 0 1))
    (b : 0 < K) (p : ∀ z ∈ ball (0:ℂ) 1, 1 < K*‖f z‖) (l : ‖e‖ < 1) :
    (1-‖e‖)*Real.log (K*‖f e‖) ≤ (1+‖e‖)*Real.log (K*‖f 0‖) ∧
      (1-‖e‖)*Real.log (K*‖f 0‖) ≤ (1+‖e‖)*Real.log (K*‖f e‖) := by
  have m (z) (hz : z ∈ ball (0:ℂ) 1) := pos_of_mul_pos_right (one_pos.trans (p z hz)) b.le
  obtain ⟨g,j,_,h⟩ := a.exists_log (fun z hz ↦ norm_pos_iff.mp (m z hz))
  let q := fun z ↦ (Real.log K:ℂ)+g z
  have d (z) (hz : z ∈ ball (0:ℂ) 1) : Real.log (K*‖f z‖) = (q z).re := by
    unfold q
    rw [Real.log_mul b.ne' (m z hz).ne',h _ hz,Complex.norm_exp,Real.log_exp,
      Complex.add_re,Complex.ofReal_re]
  rw [d _ (mem_ball_zero_iff.mpr l),d _ (mem_ball_self one_pos)]
  exact positive_real (fun x hx ↦ analyticAt_const.add (j x hx))
    (fun x hx ↦ by rw [← d x hx];exact Real.log_pos (p x hx)) l

end
end MandelbrotArea.Periods.Perturbation
