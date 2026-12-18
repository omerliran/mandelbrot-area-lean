module

public import MandelbrotArea.CutArea
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Planar integrals of a simple pole and a truncated double pole
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section


variable {a b c z w : ℂ} {i j n : ℕ} {R r t L A B : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H : ℂ → ℂ}

public lemma planar (h : ℝ → ℝ) (s : Set ℝ) (m : MeasurableSet s) :
    (∫ z : ℂ in ((norm : ℂ → ℝ) ⁻¹' s), h ‖z‖) =
      2*π * ∫ y in Ioi 0 ∩ s, y * h y := by
  rw [← integral_indicator (m.preimage (continuous_norm.measurable : Measurable (norm : ℂ → ℝ)))]
  have b : (fun z : ℂ ↦ (s.indicator h) ‖z‖) =
      ((norm : ℂ → ℝ) ⁻¹' s).indicator (fun z ↦ h ‖z‖) := by
    ext z
    by_cases v : ‖z‖ ∈ s
    · rw [indicator_of_mem v,indicator_of_mem (show z ∈ (norm : ℂ → ℝ) ⁻¹' s from v)]
    · rw [indicator_of_notMem v,indicator_of_notMem (show z ∉ (norm : ℂ → ℝ) ⁻¹' s from v)]
  rw [← b,integral_fun_norm_addHaar volume (s.indicator h),Complex.finrank_real_complex,
    Univalent.Cut.ball_area _ zero_le_one]
  have t : (fun y ↦ y ^ (2-1 : ℕ) • (s.indicator h) y) =
      s.indicator (fun y ↦ y*h y) := by
    ext y
    by_cases a : y ∈ s <;> simp [a]
  rw [t,setIntegral_indicator m]
  simp
  ring

public lemma pole_integrable₀ (R : ℝ) :
    IntegrableOn (fun z : ℂ ↦ ‖z‖⁻¹) (ball 0 R) := by
  rw [integrableOn_fun_norm_addHaar (f:=fun x ↦ x⁻¹) volume,Complex.finrank_real_complex]
  refine (integrableOn_const (C:=(1:ℝ)) (by simp) : IntegrableOn _ (Ioo 0 R)).congr_fun
    ?_ measurableSet_Ioo
  intro y u
  simp [ne_of_gt u.1]

public lemma pole_mass₀ (p : 0 ≤ R) :
    (∫ z : ℂ in ball 0 R, ‖z‖⁻¹) = 2*π*R := by
  have u : ball (0:ℂ) R = ((norm : ℂ → ℝ) ⁻¹' Iio R) := by ext; simp
  rw [u,planar (fun y ↦ y⁻¹) _ measurableSet_Iio]
  have k : Ioi 0 ∩ Iio R = Ioo 0 R := rfl
  rw [k,setIntegral_congr_fun (g:=fun _ ↦ 1) measurableSet_Ioo
    (fun y h ↦ mul_inv_cancel₀ (ne_of_gt h.1)),setIntegral_const,smul_eq_mul,measureReal_def,
    Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal p,mul_one]

public lemma double_mass (p : 0 < r) (k : r ≤ R) :
    (∫ z : ℂ in ball 0 R \ ball 0 r, (‖z‖^2)⁻¹) = 2*π * Real.log (R/r) := by
  have e : ball (0:ℂ) R \ ball 0 r = ((norm : ℂ → ℝ) ⁻¹' Ico r R) := by
    ext z
    simp [and_comm]
  have t : Ioi 0 ∩ Ico r R = Ico r R :=
    inter_eq_right.mpr (fun _ h ↦ p.trans_le h.1)
  rw [e,planar (fun y ↦ (y^2)⁻¹) _ measurableSet_Ico,t,integral_Ico_eq_integral_Ioo,
    setIntegral_congr_fun (g:=fun x ↦ x⁻¹) measurableSet_Ioo ?_,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le k,integral_inv_of_pos p (p.trans_le k)]
  intro y h
  have := p.trans h.1
  field_simp

end
end MandelbrotArea.Periods.Pushforward
