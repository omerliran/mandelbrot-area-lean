module

public import MandelbrotArea.SurgeryParabolaDisk
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# A summable loss for dyadic displacements in a widening disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Parabola

open Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
open Cone

variable {H G : ↑components} {T D d α β u : ℝ}


public lemma offset (h : 0 ≤ u) (b : u ≤ 1) :
    (1+2*u)^2 ≤ (1-3*u/5)*(1+4*u)^2 := by
  have k := pow_le_pow_of_le_one h b (show 2 ≤ (3:ℕ) by norm_num)
  linarith only [k,pow_le_of_le_one h b (by norm_num : 2 ≠ (0:ℕ)),h]

public lemma factor (h : 0 ≤ u) (b : u ≤ 1) :
    (2-u/8-u^2/128)*(1-u/128)*(1+2*u)^2 ≤
      (2-u-u^2/128)*(1/8-u/128)*(1+4*u)^2*8 := by
  have k := pow_le_of_le_one h b (by norm_num : 2 ≠ (0:ℕ))
  have q : 0 ≤ 2-u/8-u^2/128 := by linarith only [b,k]
  have y : 0 ≤ 1-u/128 := by linarith only [b]
  have v : 0 ≤ 2-u-u^2/128 := by linarith only [b,k]
  have a : 1-3*u/5 ≤ (1-u/2)*(1-u/16) := by linarith only [h,sq_nonneg u]
  have e : (2-u/8-u^2/128)*(1-u/2) ≤ 2-u-u^2/128 := by
    have w := mul_le_mul_of_nonneg_right b h
    linarith only [w,h,mul_le_mul_of_nonneg_right k h]
  have t : (1-u/128)*(1-u/16) ≤ 8*(1/8-u/128) := by linarith only [h,k]
  have f := mul_le_mul e t (mul_nonneg y (by linarith only [b])) v
  have g := mul_le_mul_of_nonneg_left
    ((offset h b).trans (mul_le_mul_of_nonneg_right a (sq_nonneg (1+4*u)))) (mul_nonneg q y)
  linarith only [g,mul_le_mul_of_nonneg_right f (sq_nonneg (1+4*u))]

public lemma telescope (h : 0 ≤ u) (b : u ≤ 1) (p : 0 ≤ A)
    (e : (2-u-u^2/128)*(1/8-u/128)*A ≤ (2-u/8-u^2/128)*(1-u/128)*B) :
    (1+2*u)^2*A ≤ 8*(1+4*u)^2*B := by
  have q : 0 < (2-u/8-u^2/128)*(1-u/128) := by
    apply mul_pos
    · linarith only [b,pow_le_one₀ h b (n:=2)]
    linarith only [b]
  apply le_of_mul_le_mul_left _ q
  linarith only [mul_le_mul_of_nonneg_right (factor h b) p,
    mul_le_mul_of_nonneg_right e (sq_nonneg (1+4*u))]

end Parabola

end
end MandelbrotArea.Periods.Surgery
