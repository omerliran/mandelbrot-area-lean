module

public import MandelbrotArea.ShiftSpectrum
public import MandelbrotArea.CenterSpectrum
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Decay of the coefficients in the linearized pullback equation

Eliminating the normalized orbit gives a polynomial in the shift. After
multiplying by the scaling factor 1 − 2X it coincides with the critical
relation up to a nonzero constant.
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open Polynomial
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.CenterMotion
noncomputable section


variable {a b z w : ℂ} {n i j k : ℕ} {r R : ℝ}

@[expose] public def orbitRatio (a : ℂ) (i : ℕ) := critical i a / a

@[expose] public def motionPoly (a : ℂ) : ℕ → ℂ[X]
  | 0 => 0
  | i+1 => C (2 * critical i a) * X * motionPoly a i + C (orbitRatio a i ^ 2)

public lemma identity (ha : a ≠ 0) (z : ℂ) (i : ℕ) :
    a^2 * (1-2*z) * (motionPoly a i).eval z - critical i a =
      -a * Transverse.vector a z i := by
  induction i with
  | zero => simp [motionPoly,critical,Transverse.vector]
  | succ i ih =>
    rw [motionPoly,eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_X,critical,Transverse.vector]
    have e : a^2 * orbitRatio a i ^ 2 = critical i a ^ 2 := by
      unfold orbitRatio
      field_simp
    linear_combination 2 * critical i a * z * ih + (1-2*z) * e

public theorem normalized_ne (ha : a ≠ 0) (hit : critical n a = 0)
    (z : ℂ) (hz : ‖z‖ = 1) : (motionPoly a n).eval z ≠ 0 := by
  intro e
  have h := identity ha z n
  rw [e,mul_zero,hit,sub_zero] at h
  exact mul_ne_zero (neg_ne_zero.mpr ha) (vector_ne hit hz) h.symm

variable {u : ℕ → ℕ → ℂ}

public lemma follow (a : ℂ) (u0 : ∀ k, u 0 k = 0)
    (step : ∀ i < n, Tendsto (fun k ↦ u (i+1) k -
       (2 * critical i a * u i (k+1) + orbitRatio a i ^ 2 * u 1 k)) atTop (𝓝 0))
    (hi : i ≤ n) :
    Tendsto (fun k ↦ u i k - aeval shift (motionPoly a i) (u 1) k) atTop (𝓝 0) := by
  induction i with
  | zero => simp [motionPoly,u0]
  | succ i ih =>
    have e := (step i hi).add (((tendsto_add_atTop_iff_nat 1).mpr
      (ih (by omega))).const_mul (2 * critical i a))
    rw [mul_zero,add_zero] at e
    refine e.congr' (Eventually.of_forall fun k ↦ ?_)
    rw [motionPoly,map_add,map_mul,map_mul,aeval_C,aeval_C,aeval_X,LinearMap.add_apply,
      Module.End.mul_apply,Module.End.mul_apply,Module.algebraMap_end_apply,
      Module.algebraMap_end_apply]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    change _ = u (i+1) k - (2 * critical i a *
      (aeval shift (motionPoly a i) (u 1) (k+1)) + _)
    ring

public theorem decay_motion (ha : a ≠ 0) (hit : critical n a = 0)
    (u0 : ∀ k, u 0 k = 0) (un : ∀ k, u n k = 0)
    (bound : ∃ D, ∀ k, ‖u 1 k‖ ≤ D)
    (step : ∀ i < n, Tendsto (fun k ↦ u (i+1) k -
       (2 * critical i a * u i (k+1) + orbitRatio a i ^ 2 * u 1 k)) atTop (𝓝 0))
    (hi : i ≤ n) : Tendsto (u i) atTop (𝓝 0) := by
  obtain ⟨D,bv⟩ := bound
  have one : Tendsto (u 1) atTop (𝓝 0) := by
    apply decay _ (normalized_ne ha hit) bv
    simpa [un] using (follow a u0 step (le_refl n)).neg
  induction i with
  | zero => simp [funext u0]
  | succ i ih =>
    have q := (step i hi).add ((((tendsto_add_atTop_iff_nat 1).mpr (ih (by omega))).const_mul
      (2 * critical i a)).add (one.const_mul (orbitRatio a i ^ 2)))
    simpa using q

end
end MandelbrotArea.Periods.Renorm.CenterMotion
