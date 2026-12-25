module

public import MandelbrotArea.FatouOrbitTransport
public import MandelbrotArea.PushMove
public import MandelbrotArea.PushSheet
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.NormNum
import Mathlib.Order.Filter.Curry
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Bound and continuity of the Cauchy transform of a bounded coefficient
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope Tip

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

open Pushforward

/-- The unnormalized Cauchy transform on a disk containing the filled set. -/
@[expose] public def velocity (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∫ t in ball (0:ℂ) 4, f t * (t-x)⁻¹

public lemma velocity_integrable (d : Measurable f) (b : ∀ t, ‖f t‖ ≤ B) (x : ℂ) :
    IntegrableOn (fun t ↦ f t * (t-x)⁻¹) (ball 0 4) :=
  (inv_integrable _ _ _).bdd_mul d.aestronglyMeasurable (Eventually.of_forall b)

public lemma velocity_bound (d : Measurable f) (b : ∀ t, ‖f t‖ ≤ B) (x : ℂ) :
    ‖velocity f x‖ ≤ B * (2*π*4) := by
  have l := (norm_nonneg _).trans (b 0)
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans (b:=∫ t in ball (0:ℂ) 4, B*‖t-x‖⁻¹)
  · refine integral_mono (velocity_integrable d b x).norm
      ((pole_integrable x 0 4).const_mul B) (fun t ↦ ?_)
    rw [norm_mul,norm_inv]
    exact mul_le_mul_of_nonneg_right (b t) (by positivity)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (pole_max _ _ (by norm_num)) l

private lemma penalty_cts : Continuous Pushforward.penalty := by
  have e : Pushforward.penalty =
      fun t : ℝ ↦ t*(2+Real.log 4)-t*Real.log t := by
    ext t
    by_cases h : t = 0
    · simp [penalty,h]
    rw [penalty,Real.log_div (by norm_num) h]
    ring
  rw [e]
  exact (continuous_id'.mul continuous_const).sub Real.continuous_mul_log

private lemma shift (p : ‖x‖ ≤ 2) (l : ‖y-x‖ ≤ 4) :
    (∫ t in ball (0:ℂ) 4, ‖(t-x)⁻¹-(t-y)⁻¹‖) ≤ 4*π*Pushforward.penalty ‖y-x‖ := by
  let f := fun z : ℂ ↦ ‖z⁻¹-(z-(y-x))⁻¹‖
  have t : ball (0:ℂ) 4 ⊆ ball x 8 := by
    intro z m
    rw [mem_ball,dist_eq_norm]
    exact (norm_sub_le z x).trans_lt (by linarith [mem_ball_zero_iff.mp m])
  have e : (fun z ↦ ‖(z-x)⁻¹-(z-y)⁻¹‖) = fun z ↦ f (z-x) := by
    ext z
    unfold f
    rw [sub_sub_sub_cancel_right]
  rw [e]
  refine (setIntegral_mono_set (shift_integrable x (diff_integrable (y-x) 8))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ h ↦ t h)).trans ?_
  rw [shifted x 8 f]
  exact shift_cost _ l

public theorem velocity_continuous (d : Measurable f) (b : ∀ t, ‖f t‖ ≤ B)
    (p : ‖x‖ ≤ 2) : ContinuousAt (velocity f) x := by
  have l := (norm_nonneg _).trans (b 0)
  have h : Continuous (fun y : ℂ ↦ B*(4*π*Pushforward.penalty ‖y-x‖)) :=
    continuous_const.mul (continuous_const.mul (penalty_cts.comp (continuous_id'.sub
      continuous_const).norm))
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε e
  have v : B*(4*π*Pushforward.penalty ‖x-x‖) < ε := by simpa [penalty] using e
  filter_upwards [(h.tendsto x).eventually_lt_const v,ball_mem_nhds x
    (by norm_num : (0:ℝ) < 4)] with y n m
  rw [dist_comm,dist_eq_norm,velocity,velocity,← integral_sub (velocity_integrable d b x)
    (velocity_integrable d b y)]
  apply lt_of_le_of_lt _ n
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans (b:=∫ t in ball (0:ℂ) 4, B*‖(t-x)⁻¹-(t-y)⁻¹‖)
  · refine integral_mono ((velocity_integrable d b x).sub (velocity_integrable d b y)).norm
      (((inv_integrable x 0 4).sub (inv_integrable y 0 4)).norm.const_mul B) (fun t ↦ ?_)
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right (b t) (norm_nonneg _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (shift p
    (by rw [← dist_eq_norm]; exact (mem_ball.mp m).le)) l

/-- Away from the support the kernel can be differentiated under the
integral with a locally constant bound. -/
public theorem velocity_regular (d : Measurable f) (b : ∀ t, ‖f t‖ ≤ B)
    (v : ∀ᶠ t in 𝓝 x, f t = 0) : DifferentiableAt ℂ (velocity f) x := by
  obtain ⟨r,p,h⟩ := Metric.mem_nhds_iff.mp v
  have q := half_pos p
  let F := fun z t : ℂ ↦ f t * (t-z)⁻¹
  let G := fun z t : ℂ ↦ f t * ((t-z)^2)⁻¹
  have j (t z : ℂ) (m : z ∈ ball x (r/2)) (e : f t ≠ 0) : r/2 ≤ ‖t-z‖ := by
    have w : r ≤ dist t x := le_of_not_gt fun a ↦ e (h (mem_ball.mpr a))
    rw [← dist_eq_norm]
    linarith [dist_triangle t z x,mem_ball.mp m]
  have l (t z : ℂ) (m : z ∈ ball x (r/2)) : ‖G z t‖ ≤ B*((r/2)^2)⁻¹ := by
    have a := (norm_nonneg _).trans (b 0)
    by_cases e : f t = 0
    · simp only [G,e,zero_mul,norm_zero]
      positivity
    unfold G
    rw [norm_mul,norm_inv,norm_pow]
    exact mul_le_mul (b t) (by
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le (by positivity) ((sq_le_sq₀ q.le (norm_nonneg _)).mpr
        (j t z m e)))
      (by positivity) a
  have D (t z : ℂ) (m : z ∈ ball x (r/2)) : HasDerivAt (fun z ↦ F z t) (G z t) z := by
    by_cases e : f t = 0
    · simpa only [F,G,e,zero_mul] using (hasDerivAt_const z (0:ℂ))
    have n := norm_pos_iff.mp (q.trans_le (j t z m e))
    simpa only [F,G,Pi.inv_apply,neg_neg,one_div] using
      (((hasDerivAt_id' z).const_sub t).inv n).const_mul (f t)
  have a : Measurable (G x) := by unfold G; fun_prop
  have k : IntegrableOn (fun _ : ℂ ↦ B*((r/2)^2)⁻¹) (ball 0 4) :=
    integrableOn_const measure_ball_lt_top.ne
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) (ball_mem_nhds x q)
    (Eventually.of_forall fun z ↦ (velocity_integrable d b z).aestronglyMeasurable)
    (velocity_integrable d b x) a.aestronglyMeasurable (Eventually.of_forall l) k
    (Eventually.of_forall D)).2.differentiableAt

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
