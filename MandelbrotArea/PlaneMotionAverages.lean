module

public import MandelbrotArea.PlaneMotionSquare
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
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Choose

/-!
# Local mean limits from a uniform bound on squares
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Motion

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
private def cut (a : ℝ) (z : ℂ) := (1 + a*‖z‖)⁻¹ • z

private lemma cts_cut (p : 0 < A) : Continuous (cut A) :=
  ((continuous_const.add (continuous_const.mul continuous_norm)).inv₀
    (fun z ↦ by change 1 + A*‖z‖ ≠ 0; positivity)).smul continuous_id

private lemma norm_cut (p : 0 < A) (z : ℂ) : ‖cut A z‖ ≤ 1/A := by
  rw [cut,norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul,
    div_le_div_iff₀ (by positivity) p]
  linarith

private lemma err_cut (p : 0 < A) (z : ℂ) : ‖z-cut A z‖ ≤ A * ‖z‖^2 := by
  have h : z-cut A z = (A*‖z‖/(1+A*‖z‖)) • z := by
    have e : A*‖z‖/(1+A*‖z‖) = 1-(1+A*‖z‖)⁻¹ := by field_simp; ring
    rw [e,sub_smul,one_smul,cut]
  rw [h,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  nlinarith [show 0 ≤ A^2 * ‖z‖^3 from by positivity]

private lemma integral_cut (a : Continuous f) (k : IsCompact S) (p : 0 < A) :
    dist (∫ z in S, f z) (∫ z in S, cut A (f z)) ≤ A * ∫ z in S, ‖f z‖^2 := by
  have l : Continuous (fun z ↦ cut A (f z)) := (cts_cut p).comp a
  rw [dist_eq_norm,← integral_sub (a.continuousOn.integrableOn_compact k)
    (l.continuousOn.integrableOn_compact k),← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall (fun _ ↦ norm_nonneg _))
    ((continuous_const.mul (a.norm.pow _)).continuousOn.integrableOn_compact k)
    (Eventually.of_forall fun _ ↦ err_cut p _))

/-- Finite square integral bounds suffice to pass to a limit of integrals.
A bounded continuous truncation with a quadratic error avoids any
assumptions on the measurability or integrability of the pointwise limit. -/
public theorem integral_limit (k : IsCompact S) (c : ∀ t, Continuous (F t))
    (h : ∀ᵐ z ∂volume.restrict S, Tendsto (fun t ↦ F t z) (𝓝[≠] 0) (𝓝 (f z)))
    (b : 0 ≤ B) (v : ∀ᶠ t in 𝓝[≠] (0:ℂ), (∫ z in S, ‖F t z‖^2) ≤ B) :
    ∃ w, Tendsto (fun t ↦ ∫ z in S, F t z) (𝓝[≠] 0) (𝓝 w) := by
  let _ : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact k.measure_lt_top⟩
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε p ↦ ?_⟩
  let A := ε/4/(B+1)
  have a : 0 < A := by unfold A; positivity
  have d : A*B ≤ ε/4 := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    a.le).trans_eq (div_mul_cancel₀ _ (by positivity : B+1 ≠ 0))
  have u : Tendsto (fun t ↦ ∫ z in S, cut A (F t z))
      (𝓝[≠] (0:ℂ)) (𝓝 (∫ z in S, cut A (f z))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1/A)
      (Eventually.of_forall (fun t ↦ ((cts_cut a).comp (c t)).aestronglyMeasurable))
      (Eventually.of_forall (fun t ↦ Eventually.of_forall (fun z ↦ norm_cut a _)))
      (integrable_const _) ?_
    exact h.mono (fun _ e ↦ ((cts_cut a).continuousAt.tendsto.comp e))
  let w := ∫ z in S, cut A (f z)
  refine ⟨ball w (ε/2),?_,fun x m y n ↦ ?_⟩
  · rw [mem_map]
    filter_upwards [v,u (ball_mem_nhds w (by positivity : 0 < ε/4))] with t i j
    have r := (integral_cut (c t) k a).trans ((mul_le_mul_of_nonneg_left i a.le).trans d)
    exact mem_ball.mpr ((dist_triangle _ _ _).trans_lt
      ((add_lt_add_of_le_of_lt r (mem_ball.mp j)).trans_eq (by ring)))
  exact (dist_triangle_right _ _ _).trans_lt
    ((add_lt_add (mem_ball.mp m) (mem_ball.mp n)).trans_eq (by ring))

end Motion
end
end MandelbrotArea.Periods.Parapuzzle
