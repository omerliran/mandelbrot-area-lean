module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecificLimits.Normed
import Ray.Analytic.Analytic
import Mathlib.Tactic.Ring

/-!
# Linearization at a repelling fixed point

Sum the logarithm of the normalized divided difference along the
contracting inverse orbit. The sum converges geometrically on a disk.
-/

open Set Filter Function Metric
open scoped Topology

namespace MandelbrotArea.Periods.Renorm.Coverage.Fan
noncomputable section

variable {f h : ℂ → ℂ} {a : ℂ}

/-- On an attracting germ the orbit sum of a vanishing analytic germ
solves the additive functional equation. -/
private lemma orbit_sum (af : AnalyticAt ℂ f a) (fa : f a = a)
    (small : ‖deriv f a‖ < 1) (ah : AnalyticAt ℂ h a) (ha : h a = 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H a ∧ H a = 0 ∧
      ∀ᶠ z in 𝓝 a, H z = h z + H (f z) := by
  obtain ⟨q,b,l⟩ := exists_between small
  have qp := (norm_nonneg _).trans b.le
  obtain ⟨C,p⟩ := exists_gt ‖deriv h a‖
  rw [← dslope_same] at b p
  have u := af.dslope.continuousAt.norm.eventually_lt continuousAt_const b
  have v := ah.dslope.continuousAt.norm.eventually_lt continuousAt_const p
  obtain ⟨r,rp,W⟩ := Metric.mem_nhds_iff.mp
    ((af.eventually_analyticAt.and ah.eventually_analyticAt).and (u.and v))
  have shrink (z : ℂ) (hz : z ∈ ball a r) : dist (f z) a ≤ dist z a * q := by
    have t := sub_smul_dslope f a z
    rw [fa,smul_eq_mul] at t
    rw [dist_eq_norm,← t,norm_mul,dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (W hz).2.1.le (norm_nonneg _)
  have maps : MapsTo f (ball a r) (ball a r) := fun z hz ↦ mem_ball.mpr
    ((shrink z hz).trans_lt (lt_of_le_of_lt
      (mul_le_of_le_one_right dist_nonneg l.le) (mem_ball.mp hz)))
  have depth (n : ℕ) (z : ℂ) (hz : z ∈ ball a r) : dist (f^[n] z) a ≤ r * q^n := by
    induction n with
    | zero => simpa using (mem_ball.mp hz).le
    | succ n ih =>
      rw [iterate_succ_apply',pow_succ,← mul_assoc]
      exact (shrink _ (maps.iterate n hz)).trans (mul_le_mul_of_nonneg_right ih qp)
  have major (n : ℕ) (z : ℂ) (hz : z ∈ ball a r) :
      ‖h (f^[n] z)‖ ≤ r * q^n * C := by
    have t := sub_smul_dslope h a (f^[n] z)
    rw [ha,sub_zero,smul_eq_mul] at t
    rw [← t,norm_mul,← dist_eq_norm]
    exact mul_le_mul (depth n z hz) (W (maps.iterate n hz)).2.2.le
      (norm_nonneg _) (mul_nonneg rp.le (pow_nonneg qp n))
  have s := ((summable_geometric_of_lt_one qp l).mul_left r).mul_right C
  have d : DifferentiableOn ℂ f (ball a r) :=
    fun _ hz ↦ (W hz).1.1.differentiableAt.differentiableWithinAt
  have e : DifferentiableOn ℂ h (ball a r) :=
    fun _ hz ↦ (W hz).1.2.differentiableAt.differentiableWithinAt
  have an := Complex.differentiableOn_tsum_of_summable_norm (F := fun n ↦ h ∘ f^[n])
    s (fun n ↦ e.comp (d.iterate maps n) (maps.iterate n)) isOpen_ball major
  refine ⟨_,an.analyticAt (ball_mem_nhds a rp),?_,?_⟩
  · simp [iterate_fixed fa,ha]
  filter_upwards [ball_mem_nhds a rp] with z hz
  have summ : Summable (fun n ↦ h (f^[n] z)) := s.of_norm_bounded fun n ↦ major n z hz
  exact summ.tsum_eq_zero_add

/-- Koenigs coordinates normalized to have derivative one. -/
public theorem linearize {g : ℂ → ℂ} {a : ℂ} (ag : AnalyticAt ℂ g a) (fix : g a = a)
    (rep : 1 < ‖deriv g a‖) :
    ∃ χ : ℂ → ℂ, AnalyticAt ℂ χ a ∧ χ a = 0 ∧ deriv χ a = 1 ∧
      ∀ᶠ z in 𝓝 a, χ (g z) = deriv g a * χ z := by
  have nz := norm_pos_iff.mp (zero_lt_one.trans rep)
  have inv : ∃ f : ℂ → ℂ, AnalyticAt ℂ f a ∧ f a = a ∧
      deriv f a = (deriv g a)⁻¹ ∧ ∀ᶠ z in 𝓝 a, f (g z) = z := by
    have A := ag.analyticAt_localInverse nz
    have L := ag.hasStrictDerivAt.eventually_left_inverse nz
    have F := L.self_of_nhds
    have D := (ag.hasStrictDerivAt.to_localInverse nz).hasDerivAt
    rw [fix] at A F D
    exact ⟨_,A,F,D.deriv,L⟩
  obtain ⟨f,af,fa,d,left⟩ := inv
  have sm : ‖deriv f a‖ < 1 := by
    rw [d,norm_inv]
    exact inv_lt_one_of_one_lt₀ rep
  -- Along the inverse orbit, exp (H z) corrects the discrepancy
  -- between the divided difference and its value at the fixed point.
  let u := fun w ↦ deriv g a * dslope f a w
  have au : AnalyticAt ℂ u a := analyticAt_const.fun_mul af.dslope
  have ua : u a = 1 := by
    unfold u
    rw [dslope_same,d,mul_inv_cancel₀ nz]
  have loga := au.clog (by rw [ua]; exact Complex.one_mem_slitPlane)
  obtain ⟨H,A,B,E⟩ := orbit_sum af fa sm loga (by rw [ua,Complex.log_one])
  refine ⟨fun z ↦ (z-a)*Complex.exp (H z),
    (analyticAt_id.fun_sub analyticAt_const).fun_mul A.cexp',by simp,?_,?_⟩
  · have D := ((hasDerivAt_id' a).sub_const a).mul A.cexp'.differentiableAt.hasDerivAt
    simpa [B,Pi.mul_def] using D.deriv
  have t := ag.continuousAt.tendsto
  rw [fix] at t
  filter_upwards [left,t.eventually E,t.eventually
    (au.continuousAt.eventually_ne (ua.trans_ne one_ne_zero))] with z hz eq ne
  have s := sub_smul_dslope f a (g z)
  rw [smul_eq_mul,hz,fa] at s
  rw [eq,hz,Complex.exp_add,Complex.exp_log ne,← s]
  unfold u
  ring

end
end MandelbrotArea.Periods.Renorm.Coverage.Fan
