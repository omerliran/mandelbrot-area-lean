module

public import MandelbrotArea.SurgeryMean
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A positive harmonic weight for a disk based at an arbitrary mark
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

open scoped ComplexConjugate

/-- The radius four agrees with the domain of the coverage chart. -/
public structure Projection (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f (ball 0 4)
  zero : f 0 = 0
  into : MapsTo f (ball 0 4) Renorm.disk

public lemma Projection.schwarz (u : Projection f) (m : x ∈ ball (0:ℂ) 4) :
    ‖f x‖ ≤ 1/4 * ‖x‖ := by
  have a : MapsTo f (ball 0 4) (closedBall (f 0) 1) := by
    rw [u.zero]
    exact u.into.mono_right ball_subset_closedBall
  simpa [u.zero] using Complex.dist_le_div_mul_dist_of_mapsTo_ball
    u.analytic.differentiableOn a m

@[expose] public def weightAt (v x : ℂ) := (1-conj v * x)⁻¹

public lemma denominator (v : ℂ) (u : ‖x‖ < 1) :
    1-‖v‖ ≤ (1-conj v*x).re := by
  rw [Complex.sub_re,Complex.one_re]
  refine sub_le_sub_left ((Complex.re_le_norm _).trans ?_) _
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_right (norm_nonneg _) u.le

public lemma denominator_ne (h : ‖v‖ < 1) (u : ‖x‖ < 1) :
    1-conj v*x ≠ 0 := by
  have p := (sub_pos.mpr h).trans_le ((denominator v u).trans (Complex.re_le_norm _))
  exact norm_pos_iff.mp p

public lemma weight_norm (h : ‖v‖ < 1) (u : ‖x‖ < 1) :
    ‖weightAt v x‖ ≤ (1-‖v‖)⁻¹ := by
  rw [weightAt,norm_inv]
  exact inv_anti₀ (sub_pos.mpr h) ((denominator v u).trans (Complex.re_le_norm _))

public lemma weight_pos (h : ‖v‖ < 1) (u : ‖x‖ < 1) :
    0 < (weightAt v x).re := by
  rw [weightAt,Complex.inv_re,Complex.normSq_eq_norm_sq]
  exact div_pos ((sub_pos.mpr h).trans_le (denominator v u))
    (pow_pos (norm_pos_iff.mpr (denominator_ne h u)) _)

public lemma denominator_upper (h : ‖v‖ < 1) (e : dist x v ≤ s*(1-‖v‖)) :
    ‖1-conj v*x‖ ≤ (2+s)*(1-‖v‖) := by
  have y : ‖1-conj v*v‖ ≤ 2*(1-‖v‖) := by
    rw [mul_comm (conj v),Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith [norm_nonneg v])]
    nlinarith
  rw [dist_eq_norm] at e
  have t : ‖conj v*(x-v)‖ ≤ s*(1-‖v‖) := by
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.le).trans e
  rw [show 1-conj v*x = (1-conj v*v) - conj v*(x-v) by ring,add_mul]
  exact norm_sub_le_of_le y t

public lemma detects (h : ‖v‖ < 1) (u : ‖x‖ < 1) (e : dist x v ≤ s*(1-‖v‖)) :
    1 ≤ ((2+s)^2*(1-‖v‖)) * (weightAt v x).re := by
  have q := (sub_pos.mpr h).le
  rw [weightAt,Complex.inv_re,Complex.normSq_eq_norm_sq,← mul_div_assoc,
    le_div_iff₀ (pow_pos (norm_pos_iff.mpr (denominator_ne h u)) _),one_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (denominator_upper h e) 2).trans ?_
  rw [mul_pow,show (1-‖v‖)^2 = _ from sq _,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (denominator v u) (mul_nonneg (sq_nonneg _) q)

public lemma Projection.weight (u : Projection f) (h : ‖v‖ < 1) :
    AnalyticOnNhd ℂ (weightAt v ∘ f) (ball 0 4) :=
  fun x m ↦ (analyticAt_const.sub (analyticAt_const.mul (u.analytic x m))).inv
    (denominator_ne h (mem_ball_zero_iff.mp (u.into m)))

public lemma Projection.weight_norm (u : Projection f) (h : ‖v‖ < 1) :
    ∀ z ∈ ball 0 4, ‖(weightAt v ∘ f) z‖ ≤ (1-‖v‖)⁻¹ :=
  fun _ m ↦ Surgery.weight_norm h (mem_ball_zero_iff.mp (u.into m))

end
end MandelbrotArea.Periods.Surgery
