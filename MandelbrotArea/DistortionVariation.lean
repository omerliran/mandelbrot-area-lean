module

public import MandelbrotArea.DistortionUpper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Variation on a path and on a closed loop
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

private lemma path_integral (h : AbsolutelyContinuousOnInterval φ p q) (l : p ≤ q)
    (i : IntegrableOn ψ (Ioo p q))
    (k : ∀ᵐ t ∂volume.restrict (Ioo p q), |deriv φ t| ≤ ψ t) :
    (∫ t in p..q, |deriv φ t|) ≤ ∫ t in Ioo p q, ψ t := by
  rw [intervalIntegral.integral_of_le l,integral_Ioc_eq_integral_Ioo]
  exact integral_mono_ae
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le l).mp h.intervalIntegrable_deriv).abs i k

private lemma path_endpoints (h : AbsolutelyContinuousOnInterval φ p q) (l : p ≤ q) :
    |φ q - φ p| ≤ ∫ t in p..q, |deriv φ t| := by
  rw [← h.integral_deriv_eq_sub,intervalIntegral.integral_of_le l,
    intervalIntegral.integral_of_le l]
  exact abs_integral_le_integral_abs

private lemma path_inside (h : AbsolutelyContinuousOnInterval φ p q) (a : p ≤ s)
    (b : s ≤ t) (c : t ≤ q) : AbsolutelyContinuousOnInterval φ s t := by
  apply h.mono
  rw [uIcc_of_le b,uIcc_of_le (a.trans (b.trans c))]
  exact Icc_subset_Icc a c

private lemma ordered_variation (h : AbsolutelyContinuousOnInterval φ p q)
    (i : IntegrableOn ψ (Ioo p q))
    (k : ∀ᵐ v ∂volume.restrict (Ioo p q), |deriv φ v| ≤ ψ v)
    (a : p ≤ s) (b : s ≤ t) (c : t ≤ q) :
    |φ t - φ s| ≤ (∫ v in Ioo p q, ψ v) ∧
    (φ p = φ q → 2*|φ t - φ s| ≤ ∫ v in Ioo p q, ψ v) := by
  have ps := path_inside h le_rfl a (b.trans c)
  have st := path_inside h a b c
  have tq := path_inside h (a.trans b) c le_rfl
  have pt := path_inside h le_rfl (a.trans b) c
  have m := path_integral h (a.trans (b.trans c)) i k
  rw [← intervalIntegral.integral_add_adjacent_intervals pt.intervalIntegrable_deriv.abs
    tq.intervalIntegrable_deriv.abs,← intervalIntegral.integral_add_adjacent_intervals
    ps.intervalIntegrable_deriv.abs st.intervalIntegrable_deriv.abs] at m
  have e : |φ s - φ p| + |φ t - φ s| + |φ q - φ t| ≤ ∫ v in Ioo p q, ψ v :=
    le_trans (add_le_add (add_le_add (path_endpoints ps a) (path_endpoints st b))
      (path_endpoints tq c)) m
  constructor
  · linarith only [e, abs_nonneg (φ s - φ p), abs_nonneg (φ q - φ t)]
  intro l
  rw [l] at e
  have f := abs_sub_le (φ s) (φ q) (φ t)
  rw [abs_sub_comm (φ s) (φ t)] at f
  linarith

/-- The two arcs of a closed path each carry at least the absolute
difference of any two values. -/
public theorem variation (h : AbsolutelyContinuousOnInterval φ p q)
    (i : IntegrableOn ψ (Ioo p q))
    (k : ∀ᵐ v ∂volume.restrict (Ioo p q), |deriv φ v| ≤ ψ v)
    (a : s ∈ Icc p q) (b : t ∈ Icc p q) :
    |φ t - φ s| ≤ (∫ v in Ioo p q, ψ v) ∧
    (φ p = φ q → 2*|φ t - φ s| ≤ ∫ v in Ioo p q, ψ v) := by
  rcases le_total s t with l|l
  · exact ordered_variation h i k a.1 l b.2
  rw [abs_sub_comm]
  exact ordered_variation h i k b.1 l a.2

end
end MandelbrotArea.Periods.Distortion
