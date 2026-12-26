module

public import MandelbrotArea.StripTraceBasic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith

/-!
# A squared speed bound controls endpoint displacement
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Z : ℝ → ℂ} {s t k : ℝ}

public theorem test_integral {W : ℝ → ℝ} (p : s < t)
    (c : AnalyticOnNhd ℝ Z (Icc s t)) (i : IntegrableOn W (Icc s t))
    (d : ∀ y ∈ Icc s t, ‖deriv Z y‖ ^ 2 ≤ W y) (q : 0 < k) :
    2*k*dist (Z s) (Z t) ≤ ∫ y in Icc s t, W y + k^2 := by
  have ftc : ∫ y in Icc s t, deriv Z y = Z t - Z s := by
    have h : AnalyticOnNhd ℝ Z (uIcc s t) := by rwa [uIcc_of_le p.le]
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le p.le]
    exact intervalIntegral.integral_deriv_eq_sub (fun y m => (h y m).differentiableAt)
      h.deriv.continuousOn.intervalIntegrable
  rw [dist_comm,dist_eq_norm,← ftc]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (mul_pos zero_lt_two q).le).trans ?_
  rw [← integral_const_mul]
  have j : IntegrableOn (fun _ => k^2) (Icc s t) := continuousOn_const.integrableOn_Icc
  refine setIntegral_mono_on (c.deriv.continuousOn.norm.integrableOn_Icc.const_mul _)
    (i.add j) measurableSet_Icc ?_
  intro y m
  linarith only [d y m,sq_nonneg (‖deriv Z y‖ - k)]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
