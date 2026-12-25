module

public import MandelbrotArea.PlaneMotionCapture
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Choose

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Uniform integrability of the Cauchy kernel with a source in Lp
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace MomentDbar
open Motion
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
variable {p q : ℝ}
private def cap (q : ℝ) (z : ℂ) :=
  (ball (0:ℂ) 1).indicator (fun w ↦ ‖w‖^(-q)) z

private lemma cap_int (s : q < 2) : Integrable (cap q) volume := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  refine integrableOn_ball_of_norm_le_rpow (by simp) (C:=1) (α:=q) (by simpa using s)
    (Eventually.of_forall (fun x ↦ ?_)) ?_
  · rw [Real.norm_of_nonneg (by positivity),one_mul]
  · exact (measurable_norm.pow_const _).aestronglyMeasurable

private lemma maj (h : p.HolderConjugate q) (x z : ℂ) :
    ‖x/z‖ ≤ ‖x‖ + ‖x‖^p + cap q z := by
  have a := (Real.holderConjugate_iff.mp h).1
  have b := (Real.holderConjugate_iff.mp h.symm).1
  rw [norm_div]
  by_cases v : z ∈ ball (0:ℂ) 1
  · rw [cap,indicator_of_mem v,div_eq_mul_inv]
    have l := Real.young_inequality_of_nonneg (norm_nonneg x)
      (inv_nonneg.mpr (norm_nonneg z)) h
    rw [Real.inv_rpow (norm_nonneg _),← Real.rpow_neg (norm_nonneg _)] at l
    refine l.trans (add_le_add ?_ (div_le_self (by positivity) b.le))
    exact (div_le_self (by positivity) a.le).trans (le_add_of_nonneg_left (norm_nonneg _))
  rw [cap,indicator_of_notMem v,add_zero]
  have j : 1 ≤ ‖z‖ := le_of_not_gt (by simpa [mem_ball] using v)
  exact (div_le_self (norm_nonneg _) j).trans (le_add_of_nonneg_right (by positivity))

/-- The bound is uniform in the center of the Cauchy kernel, even on
the support of the source. -/
public theorem kernel_bound (a : Integrable f volume) (p₀ : 2 < p)
    (h : MemLp f (ENNReal.ofReal p) volume) :
    ∃ B : ℝ, ∀ z : ℂ, Integrable (fun y ↦ f y / (y-z)) volume ∧
      (∫ y, ‖f y / (y-z)‖) ≤ B := by
  let q := p/(p-1)
  have i : 1 < p := by linarith
  have k : q < 2 := by unfold q; rw [div_lt_iff₀ (by linarith : 0 < p-1)]; linarith
  have j : p.HolderConjugate q := by
    have d : 0 < p := by linarith
    apply Real.holderConjugate_iff.mpr
    refine ⟨i,?_⟩
    rw [show q = p/(p-1) from rfl,inv_div]
    field_simp
    ring
  have g := h.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr (by linarith))
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] at g
  let u := fun y ↦ ‖f y‖ + ‖f y‖^p
  have w : Integrable u volume := a.norm.add g
  refine ⟨(∫ y, u y) + ∫ y, cap q y,fun z ↦ ?_⟩
  have b := (cap_int k).comp_sub_right z
  have l : Integrable (fun y ↦ f y / (y-z)) volume :=
    (w.add b).mono' (by
      simp only [div_eq_mul_inv]
      exact a.aestronglyMeasurable.mul
        ((continuous_id.sub continuous_const).measurable.inv.aestronglyMeasurable))
      (Eventually.of_forall (fun _ ↦ maj j _ _))
  refine ⟨l,?_⟩
  have t : (∫ y, u y + cap q (y-z)) = (∫ y, u y) + ∫ y, cap q y := by
    rw [integral_add w b,integral_sub_right_eq_self]
  exact (integral_mono l.norm (w.add b) (fun y ↦ maj j _ _)).trans_eq t

end MomentDbar
end
end MandelbrotArea.Periods.Parapuzzle
