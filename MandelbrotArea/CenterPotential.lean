module

public import MandelbrotArea.AreaDisks
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrability of powers of the relative distance to the attracting centers
-/

open Set Filter MeasureTheory Metric
open scoped ENNReal
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterPotential
noncomputable section


variable {c : ℂ} {β r δ K : ℝ} {U : ↑components}

@[expose] public def unit (U : ↑components) : ℝ := √(volume.real U.val / π)
@[expose] public def reach (c : ℂ) (U : ↑components) : ℝ := dist c (central U).val / unit U
@[expose] public def kernel (β : ℝ) (x : ℂ) := (1 + ‖x‖) ^ (-β)

public lemma pos (U : ↑components) : 0 < unit U :=
  Real.sqrt_pos.mpr (div_pos (component_area_pos U) Real.pi_pos)

public lemma nonneg (c : ℂ) (U : ↑components) : 0 ≤ reach c U :=
  div_nonneg dist_nonneg (pos U).le

public lemma sq (c : ℂ) (U : ↑components) :
    reach c U ^ 2 * volume.real U.val = dist c (central U).val ^ 2 * π := by
  rw [reach,div_pow,unit,Real.sq_sqrt (by positivity)]
  have p := component_area_pos U
  have h := Real.pi_pos
  field_simp

public lemma le_score (c : ℂ) (U : ↑components) : reach c U ^ 2 ≤ score c U := by
  apply (mul_le_mul_iff_left₀ (component_area_pos U)).mp
  rw [sq,score,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (center_estimate U).2 (sq_nonneg _)

public lemma identity (β : ℝ) (c : ℂ) (U : ↑components) :
    (1+reach c U)^(-β) = kernel β ((unit U)⁻¹ • (c-(central U).val)) := by
  rw [kernel,reach,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pos U)),
    dist_eq_norm,div_eq_mul_inv,mul_comm _ (unit U)⁻¹]

public lemma density (p : 2 < β) (U : ↑components) :
    ∫⁻ c, ENNReal.ofReal ((1+reach c U)^(-β)) ∂volume =
      volume U.val * ENNReal.ofReal ((∫ x, kernel β x ∂volume) / π) := by
  have a : Integrable (kernel β) volume :=
    integrable_one_add_norm (by simpa [Complex.finrank_real_complex] using p)
  have b := (a.comp_smul (inv_pos.mpr (pos U)).ne').comp_sub_right (central U).val
  simp_rw [identity]
  rw [← ofReal_integral_eq_lintegral_ofReal b
    (Eventually.of_forall fun c ↦ by simp only [Pi.zero_apply,kernel]; positivity),
    integral_sub_right_eq_self (fun x ↦ kernel β ((unit U)⁻¹ • x)),
    Measure.integral_comp_inv_smul_of_nonneg _ (kernel β) (pos U).le,
    Complex.finrank_real_complex,smul_eq_mul,unit,Real.sq_sqrt (by positivity),
    div_mul_eq_mul_div,mul_div_assoc,ENNReal.ofReal_mul measureReal_nonneg,
    measureReal_def,ENNReal.ofReal_toReal
      (measure_ne_top_of_subset (component_sub U) Interior.finite_M)]

public theorem summable (p : 2 < β) :
    ∀ᵐ c : ℂ ∂volume, Summable (fun U : ↑components ↦ (1+reach c U)^(-β)) := by
  have m (U : ↑components) :
      Measurable (fun c ↦ ENNReal.ofReal ((1+reach c U)^(-β))) := by
    unfold reach
    fun_prop
  have g : ∫⁻ c, (∑' U : ↑components, ENNReal.ofReal ((1+reach c U)^(-β))) ∂volume ≠ ∞ := by
    rw [lintegral_tsum fun U ↦ (m U).aemeasurable]
    simp_rw [density p]
    rw [ENNReal.tsum_mul_right,component_sum]
    exact ENNReal.mul_ne_top (measure_ne_top_of_subset all_subset Interior.finite_M)
      ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum m) g] with c h
  refine (ENNReal.summable_toReal h.ne).congr fun U ↦ ?_
  have a := nonneg c U
  exact ENNReal.toReal_ofReal (by positivity)

end
end MandelbrotArea.Periods.CenterPotential
