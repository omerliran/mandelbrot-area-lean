module

public import MandelbrotArea.DistortionMean
public import MandelbrotArea.AnalyticCollar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A logarithmic disk integral detecting squared root moduli
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.LogDisk
noncomputable section

open NeutralCycle Arc
open Real (circleAverage)
variable {U V : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g : ℂ → ℂ} {r s x y B : ℝ}

/-- Integrate the logarithmic circular mean with respect to
squared radius. A polynomial zero at the origin is allowed. -/
@[expose] public def potential (f : ℂ → ℂ) : ℝ :=
  ∫ t in (0:ℝ)..4, 2*circleAverage (fun z ↦ Real.log ‖f z‖) 0 (√t)

@[expose] public def offset : ℝ := 4*Real.log 4-4

public lemma weight_integrable (u : 0 ≤ x) :
    IntervalIntegrable (fun t ↦ Real.log (max t x)) volume 0 4 := by
  rcases eq_or_lt_of_le u with h|h
  · subst x
    apply IntervalIntegrable.congr_codiscreteWithin _ intervalIntegral.intervalIntegrable_log'
    filter_upwards [self_mem_codiscreteWithin _] with t l
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 4)] at l
    exact (congrArg Real.log (max_eq_left l.1.le)).symm
  exact (show Continuous (fun t ↦ Real.log (max t x)) from
    (continuous_id.max continuous_const).log (fun _ ↦ (h.trans_le (le_max_right ..)).ne')).intervalIntegrable _ _

public lemma radial_log (u : 0 ≤ x) (b : x ≤ 4) :
    (∫ t in (0:ℝ)..4, Real.log (max t x)) = offset+x := by
  have a : (∫ t in (0:ℝ)..x, Real.log (max t x)) = x*Real.log x := by
    rw [intervalIntegral.integral_congr (g:=fun _ ↦ Real.log x)
      (fun t v ↦ by rw [uIcc_of_le u] at v;rw [max_eq_right v.2]),
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have d : (∫ t in x..4, Real.log (max t x)) =
      4*Real.log 4 - x*Real.log x - 4 + x := by
    rw [intervalIntegral.integral_congr (g:=Real.log)
      (fun t v ↦ by rw [uIcc_of_le b] at v; rw [max_eq_left v.1]),integral_log]
  have l := weight_integrable u
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (l.mono_set (by rw [uIcc_of_le u,uIcc_of_le (by norm_num : (0:ℝ) ≤ 4)]
                    exact Icc_subset_Icc_right b))
    (l.mono_set (by rw [uIcc_of_le b,uIcc_of_le (by norm_num : (0:ℝ) ≤ 4)]
                    exact Icc_subset_Icc_left u)),a,d,offset]
  ring

end
end MandelbrotArea.Periods.RadialSum.LogDisk
