module

public import MandelbrotArea.HeightDeficitBasic
import Mathlib.Tactic.Linarith

/-!
# Disks for comparing heights along a horizontal line
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {t u v : ℝ}

public theorem height_disk (h₀ : 0 < t) (l : t ≤ 1/2) (v : ℝ) :
    MapsTo (fun z => hline t v + (t:ℂ)*z) (ball (0:ℂ) 1) (band 1) := by
  intro z hz
  rw [mem_ball, dist_zero_right] at hz
  have small : ‖(t:ℂ)*z‖ < t := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h₀]
    exact mul_lt_of_lt_one_right h₀ hz
  obtain ⟨low, high⟩ := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt small)
  simp only [band, mem_ofPred_eq, Complex.add_im, hline_im]
  constructor <;> linarith

public theorem height_parameter (h₀ : 0 < t) (l : |u-v| ≤ t/3) :
    ∃ e : ℂ, ‖e‖ ≤ 1/3 ∧ hline t v + (t:ℂ)*e = hline t u := by
  refine ⟨(hline t u - hline t v) / (t:ℂ), ?_, ?_⟩
  · rw [norm_div, ← dist_eq_norm, hline_dist, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h₀, div_le_iff₀ h₀]
    linarith
  · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h₀.ne'), add_sub_cancel]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
