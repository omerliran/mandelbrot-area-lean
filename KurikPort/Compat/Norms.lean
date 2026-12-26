module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Names for norms introduced in Mathlib v4.36

These names have the same types as their v4.35 counterparts. Keeping the
aliases together avoids changing any mathematical statements downstream.
-/

public section

alias coe_nnNorm := coe_nnnorm
alias eNorm_eq_nnNorm := enorm_eq_nnnorm
alias eNorm_add_le := enorm_add_le
alias Real.eNorm_of_nonneg := Real.enorm_of_nonneg
alias continuous_nnNorm := continuous_nnnorm
alias eDist_eq_eNorm_sub := edist_eq_enorm_sub
alias continuous_eNorm := continuous_enorm
alias Real.eNorm_eq_ofReal_abs := Real.enorm_eq_ofReal_abs
alias eNorm_lt_coe := enorm_lt_coe
alias eNorm_mul := enorm_mul
alias eNorm_ne_top := enorm_ne_top
alias eNorm_neg := enorm_neg
alias eNorm_norm := enorm_norm
alias eNorm_smul := enorm_smul
alias nnDist_eq_nnNorm := nndist_eq_nnnorm
alias nnNorm_le_pi_nnNorm := nnnorm_le_pi_nnnorm
alias Real.nnNorm_of_nonneg := Real.nnnorm_of_nonneg
alias nnNorm_one := nnnorm_one
alias nnNorm_pow_le := nnnorm_pow_le
alias nnNorm_sub_le := nnnorm_sub_le
alias Real.ofReal_le_eNorm := Real.ofReal_le_enorm
alias toReal_eNorm := toReal_enorm
alias eNorm_sum_le := enorm_sum_le
alias eNorm_inv := enorm_inv
alias eNorm_lt_top := enorm_lt_top
alias nnNorm_add_le := nnnorm_add_le
alias eNorm_eq_self := enorm_eq_self
alias Real.eNorm_eq_ofReal := Real.enorm_eq_ofReal
alias eNorm_zero := enorm_zero
alias eNorm_one := enorm_one
alias eNorm_sub_le := enorm_sub_le
alias eNorm_le_coe := enorm_le_coe
alias eNorm_pow := enorm_pow
alias eNorm_eq_zero := enorm_eq_zero
alias nnNorm_mul := nnnorm_mul
alias Measurable.eNorm := Measurable.enorm
alias AEMeasurable.eNorm := AEMeasurable.enorm
alias Continuous.eNorm := Continuous.enorm
alias MeasureTheory.Integrable.eNorm := MeasureTheory.Integrable.enorm
alias MeasureTheory.AEStronglyMeasurable.eNorm := MeasureTheory.AEStronglyMeasurable.enorm
alias MeasureTheory.StronglyMeasurable.eNorm := MeasureTheory.StronglyMeasurable.enorm
alias Measurable.nnNorm := Measurable.nnnorm
alias Continuous.nnNorm := Continuous.nnnorm
alias Convex.lipschitzOnWith_of_nnNorm_deriv_le := Convex.lipschitzOnWith_of_nnnorm_deriv_le
alias Convex.lipschitzOnWith_of_nnNorm_fderiv_le := Convex.lipschitzOnWith_of_nnnorm_fderiv_le
alias lipschitzWith_of_nnNorm_fderiv_le := lipschitzWith_of_nnnorm_fderiv_le
alias lipschitzWith_of_nnNorm_deriv_le := lipschitzWith_of_nnnorm_deriv_le
alias MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal := MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal
alias MeasureTheory.eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top := MeasureTheory.eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
alias MeasureTheory.integral_norm_eq_lintegral_eNorm := MeasureTheory.integral_norm_eq_lintegral_enorm
alias MeasureTheory.memLp_top_of_bound_eNorm := MeasureTheory.memLp_top_of_bound_enorm
alias MeasureTheory.lintegral_rpow_eNorm_eq_rpow_eLpNorm' := MeasureTheory.lintegral_rpow_enorm_eq_rpow_eLpNorm'
alias MeasureTheory.eLpNorm_mono_eNorm := MeasureTheory.eLpNorm_mono_enorm
alias MeasureTheory.lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top := MeasureTheory.lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
alias MeasureTheory.Lp.eNorm_def := MeasureTheory.Lp.enorm_def
alias MeasureTheory.eLpNormEssSup_eq_essSup_eNorm := MeasureTheory.eLpNormEssSup_eq_essSup_enorm
alias MeasureTheory.eLpNormEssSup_le_of_ae_eNorm_bound := MeasureTheory.eLpNormEssSup_le_of_ae_enorm_bound
alias MeasureTheory.eLpNorm_congr_eNorm_ae := MeasureTheory.eLpNorm_congr_enorm_ae
alias MeasureTheory.eLpNorm_one_eq_lintegral_eNorm := MeasureTheory.eLpNorm_one_eq_lintegral_enorm
alias MeasureTheory.eNorm_ae_le_eLpNormEssSup := MeasureTheory.enorm_ae_le_eLpNormEssSup
alias MeasureTheory.hasFiniteIntegral_iff_eNorm := MeasureTheory.hasFiniteIntegral_iff_enorm
alias MeasureTheory.lintegral_eNorm_le_eLpNorm_one := MeasureTheory.lintegral_enorm_le_eLpNorm_one
alias MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm := MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm
alias MeasureTheory.eNorm_integral_le_lintegral_eNorm := MeasureTheory.enorm_integral_le_lintegral_enorm

