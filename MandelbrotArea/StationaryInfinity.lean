module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The order of an analytic coefficient at infinity

After inversion, multiplication by the assumed growth power removes
the singularity at zero. Factoring the finite order of this extension
gives a single power controlling the coefficient in both directions.
-/

open Set Metric Filter Function
open scoped Topology

namespace MandelbrotArea.Periods.Stationary

variable {q : ℂ → ℂ} {R₀ C : ℝ}

private lemma invert_growth {k : ℕ} (an : AnalyticOnNhd ℂ q {z : ℂ | R₀ < ‖z‖})
    (g : ∀ z : ℂ, R₀ < ‖z‖ → ‖q z‖ ≤ C * (1+‖z‖)^k) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ ∀ x : ℂ, x ≠ 0 → F x = x^k * q x⁻¹ := by
  let R := max 1 R₀
  let U := ball (0:ℂ) R⁻¹
  let f := fun x : ℂ ↦ x^k * q x⁻¹
  have rp : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have inside : U ∈ 𝓝 (0:ℂ) := ball_mem_nhds 0 (inv_pos.mpr rp)
  have far (x) (hx : x ∈ U \ {0}) : R < ‖x⁻¹‖ := by
    have xp := norm_pos_iff.mpr (show x ≠ 0 from hx.2)
    have l := (inv_lt_inv₀ (inv_pos.mpr rp) xp).mpr (mem_ball_zero_iff.mp hx.1)
    simpa only [inv_inv,norm_inv] using l
  have diff : DifferentiableOn ℂ f (U \ {0}) := by
    intro x hx
    have a := (an x⁻¹ ((le_max_right _ _).trans_lt (far x hx))).differentiableAt
    exact ((hasDerivAt_pow k x).differentiableAt.mul
      (a.comp x (differentiableAt_inv hx.2))).differentiableWithinAt
  have bound : BddAbove (norm ∘ f '' (U \ {0})) := by
    refine ⟨|C| * 2^k,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have zn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx.2
    have one : 1 ≤ ‖x⁻¹‖ := (le_max_left _ _).trans (far x hx).le
    have l : 1 + ‖x⁻¹‖ ≤ 2 * ‖x⁻¹‖ := by linarith only [one]
    have b := (g x⁻¹ ((le_max_right _ _).trans_lt (far x hx))).trans
      (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) l k)
        (by positivity) (abs_nonneg _))
    rw [comp_apply,show f x = x^k * q x⁻¹ from rfl,norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_
    rw [norm_inv,mul_pow,inv_pow,← mul_assoc |C|,mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero k zn),mul_one]
  refine ⟨update f 0 (limUnder (𝓝[≠] 0) f),
    (Complex.differentiableOn_update_limUnder_of_bddAbove inside diff bound).analyticAt inside,
    fun x hx ↦ update_of_ne hx _ _⟩

/-- The exponent at infinity is the growth bound minus the order of
the analytic numerator at zero after inversion. -/
public theorem infinity_of_growth {k : ℕ} (an : AnalyticOnNhd ℂ q {z : ℂ | R₀ < ‖z‖})
    (g : ∀ z : ℂ, R₀ < ‖z‖ → ‖q z‖ ≤ C * (1+‖z‖)^k)
    (nz : ∀ R : ℝ, ∃ z : ℂ, R < ‖z‖ ∧ q z ≠ 0) :
    ∃ (m : ℤ) (L H R : ℝ), m ≤ k ∧ 0 < L ∧ 0 < H ∧ 1 ≤ R ∧
      ∀ z : ℂ, R < ‖z‖ → L*‖z‖^m ≤ ‖q z‖ ∧ ‖q z‖ ≤ H*‖z‖^m := by
  obtain ⟨F,a,eq⟩ := invert_growth an g
  have inv_mem (r : ℝ) (p : 0 < r) (z : ℂ) (h : r⁻¹ < ‖z‖) :
      z ≠ 0 ∧ z⁻¹ ∈ ball (0:ℂ) r := by
    have zp := (inv_pos.mpr p).trans h
    refine ⟨norm_pos_iff.mp zp,mem_ball_zero_iff.mpr ?_⟩
    rw [norm_inv,inv_lt_comm₀ zp p]
    exact h
  have ne : ¬ ∀ᶠ x in 𝓝 (0:ℂ), F x = 0 := by
    intro co
    obtain ⟨r,p,h⟩ := eventually_nhds_iff_ball.mp co
    obtain ⟨z,hz,qn⟩ := nz r⁻¹
    obtain ⟨zn,mem⟩ := inv_mem r p z hz
    have t := h _ mem
    rw [eq _ (inv_ne_zero zn),inv_inv] at t
    exact mul_ne_zero (pow_ne_zero k (inv_ne_zero zn)) qn t
  obtain ⟨n,u,b,un,form⟩ := a.exists_eventuallyEq_pow_smul_nonzero_iff.mpr ne
  simp only [sub_zero,smul_eq_mul] at form
  have up := norm_pos_iff.mpr un
  have lower := b.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self up))
  have upper := b.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r,p,h⟩ := eventually_nhds_iff_ball.mp (form.and (lower.and upper))
  refine ⟨(k:ℤ)-n,‖u 0‖/2,‖u 0‖+1,max 1 r⁻¹,sub_le_self _ (by positivity),
    half_pos up,by positivity,le_max_left _ _,?_⟩
  intro z hz
  obtain ⟨zn,mem⟩ := inv_mem r p z ((le_max_right _ _).trans_lt hz)
  obtain ⟨f,lo,hi⟩ := h _ mem
  have zp := norm_pos_iff.mpr zn
  have t := congrArg norm f
  rw [eq _ (inv_ne_zero zn),inv_inv,norm_mul,norm_mul,norm_pow,norm_pow,norm_inv,
    inv_pow,inv_pow] at t
  have value : ‖q z‖ = ‖u z⁻¹‖ * ‖z‖^((k:ℤ)-n) := by
    rw [zpow_sub₀ zp.ne',zpow_natCast,zpow_natCast]
    calc
      _ = ‖z‖^k * ((‖z‖^k)⁻¹ * ‖q z‖) := (mul_inv_cancel_left₀ (pow_ne_zero _ zp.ne') _).symm
      _ = _ := by rw [t,div_eq_mul_inv]; ring
  rw [value]
  exact ⟨mul_le_mul_of_nonneg_right lo.le (by positivity),
    mul_le_mul_of_nonneg_right hi.le (by positivity)⟩

/-- Two-sided power comparison at infinity under a cubic exterior bound. -/
public theorem infinity (an : AnalyticOnNhd ℂ q {z : ℂ | R₀ < ‖z‖})
    (g : ∀ z : ℂ, R₀ < ‖z‖ → ‖q z‖ ≤ C * (1+‖z‖)^3)
    (nz : ∀ R : ℝ, ∃ z : ℂ, R < ‖z‖ ∧ q z ≠ 0) :
    ∃ (m : ℤ) (L H R : ℝ), 0 < L ∧ 0 < H ∧ 1 ≤ R ∧
      ∀ z : ℂ, R < ‖z‖ → L*‖z‖^m ≤ ‖q z‖ ∧ ‖q z‖ ≤ H*‖z‖^m := by
  obtain ⟨m,L,H,R,_,h⟩ := infinity_of_growth an g nz
  exact ⟨m,L,H,R,h⟩

end MandelbrotArea.Periods.Stationary
