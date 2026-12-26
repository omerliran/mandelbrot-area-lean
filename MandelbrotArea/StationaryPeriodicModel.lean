module

public import MandelbrotArea.StationaryKernel
public import MandelbrotArea.StationaryPowerGrowth
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Ray.Analytic.Analytic

/-!
# Periodic differentials with double poles

The period kernel has principal part one over the coordinate at zero.
Its square and a suitable multiple of the kernel remove both singular
terms of the differential. Translation extends the regular remainder
through every integer, and polynomial growth makes it constant.
-/

open Set Filter Function
open scoped Topology

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {q : ℂ → ℂ} {d b : ℂ}

local notation "Z" => Set.range (fun m : ℤ ↦ (m:ℂ))

/-- The kernel has a simple pole of residue one at zero. -/
public lemma periodKernel_part :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), periodKernel z = 1/z + g z := by
  let V (z : ℂ) := (Complex.exp (z*periodL)-1) / periodL
  have dV (z : ℂ) : HasDerivAt V (Complex.exp (z*periodL)) z := by
    simpa only [one_mul, mul_div_cancel_right₀ _ periodL_ne] using!
      ((((hasDerivAt_id' z).mul_const periodL).cexp.sub_const 1).div_const periodL)
  have a : AnalyticAt ℂ V 0 :=
    (show Differentiable ℂ V from fun z ↦ (dV z).differentiableAt).analyticAt 0
  have v0 : V 0 = 0 := by simp [V]
  have s : dslope V 0 0 = 1 := by rw [dslope_same, (dV 0).deriv, zero_mul, Complex.exp_zero]
  let u (z : ℂ) := 1 / dslope V 0 z
  have an : AnalyticAt ℂ u 0 := analyticAt_const.div a.dslope (s.trans_ne one_ne_zero)
  have u0 : u 0 = 1 := by simp only [u, s, div_one]
  refine ⟨dslope u 0, an.dslope, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have nz : z ≠ 0 := hz
  have uz : u z = z * periodKernel z := by
    unfold u
    rw [dslope_of_ne _ nz, slope_def_field, v0, sub_zero, sub_zero, div_div_eq_mul_div,
      one_mul]
    unfold V
    rw [div_div_eq_mul_div, periodKernel, mul_div_assoc]
  rw [dslope_of_ne _ nz, slope_def_field, u0, uz, sub_zero, sub_div, mul_div_cancel_left₀ _ nz,
    add_sub_cancel]

private lemma regular_part
    (part : ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
      q z = f z + d/z^2 + b/z) :
    ∃ (B : ℂ) (F : ℂ → ℂ), AnalyticAt ℂ F 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
      q z - (d*periodKernel z^2 + B*periodKernel z) = F z := by
  obtain ⟨f, a, eq⟩ := part
  obtain ⟨g, c, kernel⟩ := periodKernel_part
  let B := b - 2*d*g 0
  let F (z : ℂ) := f z - d*g z^2 - B*g z - 2*d*dslope g 0 z
  have an : AnalyticAt ℂ F 0 :=
    ((a.sub (analyticAt_const.mul (c.pow 2))).sub (analyticAt_const.mul c)).sub
      (analyticAt_const.mul c.dslope)
  refine ⟨B, F, an, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eq, kernel] with z hz e k
  have nz : z ≠ 0 := hz
  unfold F
  rw [e, k, dslope_of_ne _ nz, slope_def_field, sub_zero]
  unfold B
  field_simp
  ring

private lemma near_zero {z : ℂ} (small : ‖z‖ < 1) (nz : z ≠ 0) : z ∉ Z := by
  rintro ⟨m, rfl⟩
  have ne : m ≠ 0 := fun h ↦ nz (by simp [h])
  rw [Complex.norm_intCast] at small
  exact small.not_ge (by exact_mod_cast Int.one_le_abs ne)

private lemma eventually_off {z : ℂ} (off : z ∉ Z) : ∀ᶠ w in 𝓝 z, w ∉ Z := by
  have c : ContinuousAt (fun w : ℂ ↦ Complex.exp (w*periodL)) z :=
    (analyticAt_id.mul analyticAt_const).cexp.continuousAt
  filter_upwards [c.eventually_ne (mt (period_exp_eq_one_iff z).mp off)] with w hw
  exact mt (period_exp_eq_one_iff w).mpr hw

/-- Remove the same local singularity at every integer by translation. -/
private lemma entire_extension {u F : ℂ → ℂ} (an : AnalyticOnNhd ℂ u Zᶜ)
    (per : ∀ z ∈ Zᶜ, u (z+1) = u z) (a : AnalyticAt ℂ F 0)
    (eq : ∀ᶠ z in 𝓝[≠] (0:ℂ), u z = F z) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ Periodic G 1 ∧ ∀ z ∈ Zᶜ, G z = u z := by
  classical
  let G (z : ℂ) := if z ∈ Z then F 0 else u z
  have away (z : ℂ) (hz : z ∉ Z) : G z = u z := ite_eq_right hz
  have p : Periodic G 1 := by
    intro z
    have h : z+1 ∈ Z ↔ z ∈ Z := by
      rw [← period_exp_eq_one_iff, ← period_exp_eq_one_iff, add_mul, one_mul,
        Complex.exp_add, show Complex.exp periodL = 1 from Complex.exp_two_pi_mul_I, mul_one]
    by_cases m : z ∈ Z
    · unfold G
      rw [ite_eq_left (h.mpr m), ite_eq_left m]
    rw [away _ (mt h.mp m), away _ m, per z m]
  have g0 : AnalyticAt ℂ G 0 := by
    refine a.congr ?_
    filter_upwards [eventually_nhdsWithin_iff.mp eq, Metric.ball_mem_nhds (0:ℂ) one_pos] with z l hz
    by_cases h : z = 0
    · subst z
      have m : (0:ℂ) ∈ Z := ⟨0, Int.cast_zero⟩
      exact (show G 0 = F 0 from ite_eq_left m).symm
    exact (l h).symm.trans (away _ (near_zero (mem_ball_zero_iff.mp hz) h)).symm
  refine ⟨G, ?_, p, away⟩
  intro z
  by_cases m : z ∈ Z
  · obtain ⟨n, rfl⟩ := m
    have t : AnalyticAt ℂ (fun w ↦ G (w-n)) n :=
      g0.comp_of_eq (f := fun w : ℂ ↦ w-n) (analyticAt_id.sub analyticAt_const) (sub_self _)
    exact (t.congr (Eventually.of_forall fun x ↦ by
      simpa only [mul_one] using p.sub_int_mul_eq (x := x) n)).differentiableAt
  exact ((an z m).congr ((eventually_off m).mono fun w h ↦ (away _ h).symm)).differentiableAt

private lemma model_bound (d B : ℂ) (z : ℂ) (hz : 1 ≤ |z.im|) :
    ‖d*periodKernel z^2 + B*periodKernel z‖ ≤
      ‖d‖*(2*‖periodL‖)^2 + ‖B‖*(2*‖periodL‖) := by
  have p := periodKernel_bound z hz
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_pow, norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) p 2) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left p (norm_nonneg _))

/-- An integer-periodic differential of cubic growth at both ends of
the strip is quadratic in the period kernel if its pole order at zero
is at most two. Its double coefficient is preserved. -/
public theorem periodic_model (an : AnalyticOnNhd ℂ q Zᶜ)
    (per : ∀ z ∈ Zᶜ, q (z+1) = q z)
    (growth : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ |z.im| → ‖q z‖ ≤ C * (1+‖z‖)^3)
    (part : ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
      q z = f z + d/z^2 + b/z) :
    ∃ B C : ℂ, ∀ z ∈ Zᶜ, q z = d*periodKernel z^2 + B*periodKernel z + C := by
  obtain ⟨B, F, a, eq⟩ := regular_part part
  let u (z : ℂ) := q z - (d*periodKernel z^2 + B*periodKernel z)
  have reg : AnalyticOnNhd ℂ u Zᶜ := by
    intro z hz
    have h := periodKernel_analytic hz
    exact (an z hz).sub ((analyticAt_const.mul (h.pow 2)).add (analyticAt_const.mul h))
  have p (z : ℂ) (hz : z ∈ Zᶜ) : u (z+1) = u z := by
    unfold u
    rw [per z hz, periodKernel_periodic z]
  obtain ⟨G, dG, period, same⟩ := entire_extension reg p a eq
  obtain ⟨D, bound⟩ := growth
  let K := ‖d‖*(2*‖periodL‖)^2 + ‖B‖*(2*‖periodL‖)
  have large (z : ℂ) (hz : 1 ≤ |z.im|) : ‖G z‖ ≤ (D+K)*(1+‖z‖)^3 := by
    have off : z ∈ Zᶜ := by
      rintro ⟨m, rfl⟩
      norm_num at hz
    rw [same z off, add_mul]
    refine (norm_sub_le_of_le (bound z hz) (model_bound d B z hz)).trans (add_le_add le_rfl ?_)
    exact le_mul_of_one_le_right (show 0 ≤ K by unfold K; positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z)))
  have constant := periodic_growth dG period ⟨D+K, large⟩
  refine ⟨B, G 0, fun z hz ↦ ?_⟩
  rw [← constant z, same z hz]
  exact (add_sub_cancel _ _).symm

end
end MandelbrotArea.Periods.Stationary
