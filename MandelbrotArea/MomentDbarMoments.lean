module

public import MandelbrotArea.MomentDbarKernel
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

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The first circle moment of the Cauchy transform
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace MomentDbar
open Motion
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
variable {p q : ℝ}
open Real (circleAverage)

/-- The moment extracts the antiholomorphic linear part at the center. -/
@[expose] public def moment (g : ℂ → ℂ) (x : ℂ) (r : ℝ) :=
  circleAverage (fun z ↦ (z-x)*g z) x r

/-- Sign convention of the principal integral in the Beltrami solution. -/
@[expose] public def transform (f : ℂ → ℂ) (z : ℂ) :=
  -(π:ℂ)⁻¹ * ∫ w, f w / (w-z)

public lemma moment_kernel (x w d : ℂ) (s : 0 < r) (j : w ∉ sphere x r) :
    circleAverage (fun z ↦ (z-x) * (d/(w-z))) x r =
    -((closedBall x r).indicator (fun _ ↦ d) w) := by
  rcases lt_or_gt_of_ne (mem_sphere.not.mp j) with e|e
  · have g : DiffContOnCl ℂ (fun _ : ℂ ↦ -d) (ball x |r|) := diffContOnCl_const
    have h : w ∈ ball x |r| := mem_ball.mpr (by rwa [abs_of_pos s])
    rw [indicator_of_mem (mem_closedBall.mpr e.le)]
    have t (z : ℂ) : (z-x)*(d/(w-z)) = ((z-x)/(z-w)) • (-d) := by
      rw [smul_eq_mul,← neg_sub z w,div_neg]
      ring
    simp_rw [t]
    exact g.circleAverage_smul_div h
  have b : w ∉ closedBall x r := fun t ↦ e.not_ge (mem_closedBall.mp t)
  rw [indicator_of_notMem b,neg_zero]
  let F := fun z ↦ (z-x)*(d/(w-z))
  have h : AnalyticOnNhd ℂ F (closedBall x |r|) := by
    rw [abs_of_pos s]
    intro z m
    have k : w-z ≠ 0 := sub_ne_zero.mpr (fun a ↦ b (a.symm ▸ m))
    exact (analyticAt_id.sub analyticAt_const).mul
      (analyticAt_const.div (analyticAt_const.sub analyticAt_id) k)
  have q : DiffContOnCl ℂ F (ball x |r|) := by
    exact ⟨h.differentiableOn.mono ball_subset_closedBall,
      h.continuousOn.mono closure_ball_subset_closedBall⟩
  exact q.circleAverage.trans (by simp [F])

private def strip (f : ℂ → ℂ) (x : ℂ) (r : ℝ) (t : ℝ) (w : ℂ) :=
  (circleMap x r t - x) * (f w / (w - circleMap x r t))

private lemma cauchy_prod (a : Integrable f volume) (p₀ : 2 < p)
    (h : MemLp f (ENNReal.ofReal p) volume) (s : 0 < r) (x : ℂ) :
    Integrable (uncurry (strip f x r))
      ((volume.restrict (Ioc (0:ℝ) (2*π))).prod volume) := by
  obtain ⟨B,k⟩ := kernel_bound a p₀ h
  have d := (continuous_circleMap x r).comp (continuous_fst (Y:=ℂ))
  have m : AEStronglyMeasurable (uncurry (strip f x r))
      ((volume.restrict (Ioc (0:ℝ) (2*π))).prod volume) := by
    unfold uncurry strip
    simp only [div_eq_mul_inv]
    exact (d.sub continuous_const).aestronglyMeasurable.mul
      (a.aestronglyMeasurable.comp_snd.mul (continuous_snd.sub d).measurable.inv.aestronglyMeasurable)
  rw [integrable_prod_iff m]
  refine ⟨Eventually.of_forall (fun t ↦ (k (circleMap x r t)).1.const_mul (circleMap x r t - x)),?_⟩
  refine (integrable_const (r*B)).mono' m.norm.integral_prod_right'
    (Eventually.of_forall (fun t ↦ ?_))
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
  simp only [strip,uncurry,norm_mul,integral_const_mul,
    mem_sphere_iff_norm.mp (circleMap_mem_sphere x s.le t)]
  exact mul_le_mul_of_nonneg_left (k _).2 s.le

public theorem moment_transform (a : Integrable f volume) (p₀ : 2 < p)
    (h : MemLp f (ENNReal.ofReal p) volume) (s : 0 < r) (x : ℂ) :
    moment (transform f) x r = (π:ℂ)⁻¹ * ∫ w in closedBall x r, f w := by
  have b : circleAverage (fun z ↦ ∫ w, (z-x) * (f w / (w-z))) x r =
      ∫ w, circleAverage (fun z ↦ (z-x) * (f w / (w-z))) x r := by
    simp only [Real.circleAverage,intervalIntegral.integral_of_le
      (show (0:ℝ) ≤ 2*π by positivity),integral_smul]
    exact congrArg ((2*π)⁻¹ • ·) (integral_integral_swap (cauchy_prod a p₀ h s x))
  have q : ∀ᵐ w : ℂ ∂volume, w ∉ sphere x r :=
    ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using
      Measure.addHaar_sphere (volume : Measure ℂ) x r)
  have i : circleAverage (fun z ↦ ∫ w, (z-x) * (f w / (w-z))) x r =
      -(∫ w in closedBall x r, f w) := by
    rw [b,← integral_indicator measurableSet_closedBall,← integral_neg]
    apply integral_congr_ae
    filter_upwards [q] with w e
    rw [moment_kernel x w (f w) s e]
    by_cases m : w ∈ closedBall x r <;> simp [m]
  have u : (fun z ↦ (z-x)*transform f z) =
      (-(π:ℂ)⁻¹) • (fun z ↦ ∫ w, (z-x) * (f w / (w-z))) := by
    ext z
    simp only [transform,Pi.smul_apply,smul_eq_mul,integral_const_mul]
    ring
  rw [moment,u,Real.circleAverage_smul,i,smul_eq_mul,neg_mul_neg]

end MomentDbar
end
end MandelbrotArea.Periods.Parapuzzle
