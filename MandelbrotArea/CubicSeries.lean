module

public import MandelbrotArea.WeightedPoles
public import MandelbrotArea.Taylor
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Analytic power series with a cubic majorant

We use the same Taylor coefficient convention for the dynamical
determinant and all of its analytic transforms.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


variable {b : ℕ → ℂ} {r : ℝ}

@[expose] public def analyticSum (b : ℕ → ℂ) (z : ℂ) :=
  ∑' n, z^n * b n

public lemma cubic_geom (p : 0 ≤ r) (h : r < 1) :
    Summable (fun n : ℕ ↦ ((n:ℝ)+1)^3*r^n) := by
  have k := summable_pow_mul_geometric_of_norm_lt_one 3
    (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg p])
  refine Summable.of_norm_bounded_eventually_nat (k.mul_left 8) ?_
  filter_upwards [eventually_ge_atTop 1] with n u
  rw [Real.norm_of_nonneg (by positivity),← mul_assoc,show (8:ℝ)=2^3 by norm_num,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith [show (1:ℝ) ≤ n by exact_mod_cast u]) _) (by positivity)

public lemma cubic_sum (h : ∀ n : ℕ, ‖b n‖ ≤ ((n:ℝ)+1)^3) (l : ‖z‖ < 1) :
    Summable (fun n ↦ z^n * b n) := by
  refine (cubic_geom (norm_nonneg _) l).of_norm_bounded ?_
  intro i
  rw [norm_mul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (by positivity)

public lemma in_disk : z ∈ Metric.eball (0:ℂ) 1 ↔ ‖z‖ < 1 := by
  rw [Metric.mem_eball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_one]

public lemma power_series (s : ∀ z : ℂ, ‖z‖ < 1 → Summable (fun n ↦ z^n * b n)) :
    HasFPowerSeriesOnBall (analyticSum b) (.ofScalars ℂ b) 0 1 := by
  refine ⟨?_,zero_lt_one,?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt (fun r h ↦
      FormalMultilinearSeries.le_radius_of_summable _ ?_)
    have v : (r:ℝ) < 1 := by exact_mod_cast h
    have j := (s r (by simpa using v)).norm
    simpa only [FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg r.coe_nonneg,mul_comm] using j
  intro z h
  rw [zero_add]
  refine (s z (in_disk.mp h)).hasSum.congr_fun ?_
  intro n
  rw [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,mul_comm]

public lemma sum_analytic (s : ∀ z : ℂ, ‖z‖ < 1 → Summable (fun n ↦ z^n * b n))
    (h : ‖w‖ < 1) : AnalyticAt ℂ (analyticSum b) w :=
  (power_series s).analyticOnNhd _ (in_disk.mpr h)

public lemma sum_coeff (s : ∀ z : ℂ, ‖z‖ < 1 → Summable (fun n ↦ z^n * b n)) (n : ℕ) :
    coeff (analyticSum b) n = b n := by
  have h := power_series s
  have v : HasFPowerSeriesAt (analyticSum b) (.ofScalars ℂ (coeff (analyticSum b))) 0 :=
    h.analyticAt.hasFPowerSeriesAt
  have e := v.eq_formalMultilinearSeries h.hasFPowerSeriesAt
  have u := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p n (fun _ ↦ 1)) e
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq,one_pow,smul_eq_mul,mul_one] using u

end
end MandelbrotArea.Periods.Susceptibility
