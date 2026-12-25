module

public import MandelbrotArea.PlaneMotionTrace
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

/-!
# Uniform integral bounds on complex difference quotients
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Motion

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
/-- Fubini for moving disks. The loss from averaging a disk of radius r
is bounded by its area, independently of the measure in the other variable. -/
private lemma moving_disk [IsLocallyFiniteMeasure μ] (m : MeasurableSet S)
    (_k : MeasurableSet T) (t : μ T ≠ ⊤) (p : 0 ≤ r) (d : 0 ≤ C)
    {g : ℂ → ℝ} (a : Continuous g) (b : ∀ z, 0 ≤ g z)
    (h : ∀ z ∈ S, closedBall z r ⊆ T ∧ g z ≤ C * μ.real (closedBall z r)) :
    (∫ z in S, g z) ≤ C * (r^2*π) * μ.real T := by
  let A := {q : ℂ × ℂ | dist q.2 q.1 ≤ r}
  have l : MeasurableSet A :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  let α := volume.restrict S
  let β := μ.restrict T
  have e : ∫⁻ z, ENNReal.ofReal (g z) ∂α ≤
      ENNReal.ofReal C * ((α.prod β) A) := by
    rw [Measure.prod_apply l,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem m] with x v
    obtain ⟨u,y⟩ := h _ v
    have w : β (Prod.mk x ⁻¹' A) = μ (closedBall x r) := by
      change μ.restrict T (closedBall x r) = _
      rw [Measure.restrict_apply measurableSet_closedBall,inter_eq_left.mpr u]
    rw [w,← ENNReal.ofReal_toReal (measure_closedBall_lt_top (μ:=μ) (x:=x) (r:=r)).ne,
      ← ENNReal.ofReal_mul d]
    exact ENNReal.ofReal_le_ofReal y
  have q : (α.prod β) A ≤ volume (closedBall (0:ℂ) r) * μ T := by
    rw [Measure.prod_apply_symm l]
    calc
      _ ≤ ∫⁻ _z, volume (closedBall (0:ℂ) r) ∂β := by
        refine lintegral_mono (fun z ↦ ?_)
        have q : (fun x ↦ (x,z)) ⁻¹' A = closedBall z r := by
          ext x
          exact (show dist z x ≤ r ↔ dist x z ≤ r by rw [dist_comm])
        rw [q,← show volume (closedBall z r) = volume (closedBall (0:ℂ) r) by simp]
        exact Measure.restrict_le_self _
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]
  have n := e.trans (mul_le_mul_right q _)
  have w : ENNReal.ofReal C * (volume (closedBall (0:ℂ) r) * μ T) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top measure_closedBall_lt_top.ne t)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall b) a.aestronglyMeasurable]
  have u := ENNReal.toReal_mono w n
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal d,Complex.volume_closedBall,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal p,
    ENNReal.coe_toReal,NNReal.coe_real_pi] at u
  exact u.trans_eq (mul_assoc _ _ _).symm

/-- Complex difference quotients with increments of any argument. -/
@[expose] public def quotient (f : ℂ → ℂ) (t z : ℂ) := (f (z+t)-f z)/t

public lemma quotient_cont (d : Continuous f) (t : ℂ) : Continuous (quotient f t) :=
  ((d.comp (continuous_id.add continuous_const)).sub d).div_const t

public theorem SquareBound.square_integral [IsLocallyFiniteMeasure μ]
    (h : SquareBound f μ C) (d : Continuous f) (x : ℂ) (R : ℝ) (w : z ≠ 0) (u : ‖z‖ ≤ 1) :
    (∫ y in closedBall x R, ‖quotient f z y‖^2) ≤ C * π * μ.real (closedBall x (R+1)) := by
  have k := norm_pos_iff.mpr w
  have a (y) (v : y ∈ closedBall x R) : closedBall y ‖z‖ ⊆ closedBall x (R+1) ∧
      ‖quotient f z y‖^2 ≤ (C / ‖z‖^2) * μ.real (closedBall y ‖z‖) := by
    refine ⟨closedBall_subset_closedBall' (by linarith [mem_closedBall.mp v]),?_⟩
    have m := h.2 y (y+z)
    rw [dist_comm (f y),dist_eq_norm,dist_comm y,dist_eq_norm,add_sub_cancel_left] at m
    unfold quotient
    rw [norm_div,div_pow,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right m (sq_nonneg _)
  have v := moving_disk measurableSet_closedBall measurableSet_closedBall
    measure_closedBall_lt_top.ne k.le (div_nonneg h.1.le (sq_nonneg _))
    ((quotient_cont d z).norm.pow 2) (fun _ ↦ sq_nonneg _) a
  exact v.trans_eq (by field_simp)

end Motion
end
end MandelbrotArea.Periods.Parapuzzle
