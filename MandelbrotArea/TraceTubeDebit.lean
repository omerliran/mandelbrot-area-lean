module

public import MandelbrotArea.TraceTubeCost
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Splitting the two Jacobian contributions at the stopping time
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

open MeasureTheory
open scoped ENNReal Classical
variable {S U : Set ℂ} {P : ℕ → Set ℂ} {Y : ℂ → ℝ≥0∞}

@[expose] public def charge (d : ℝ) := ENNReal.ofReal (2*d^2)

public lemma debit (A B C D R : ℂ) (q : ‖R‖ ≤ b)
    (e : A = B+C*R) (h : 1 ≤ a*‖D‖) :
    jac A ≤ charge b * jac C + charge a * (jac D * jac B) := by
  have w : ‖A‖ ≤ a*‖D‖*‖B‖+b*‖C‖ := by
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add
      (le_mul_of_one_le_left (norm_nonneg _) h) ?_)
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right q (norm_nonneg _)
  rw [jac,charge,jac,charge,jac,jac,← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) w 2).trans (by
    linarith only [sq_nonneg (a*‖D‖*‖B‖-b*‖C‖)]))

public theorem transport (s : NoShort c (depth h)) (e : Confined c z (depth h))
    (u : m ≤ depth h) (l : m ≤ n) (H : Clear c z m ((scale h)^128))
    (v : 1 ≤ loss h j * ‖mulAt c z m‖) :
    param n c z ≤ charge (total h) * phase n c z + charge (loss h j) *
      (jac (mulAt c z m) * param (n-m) c ((quad c)^[m] z)) := by
  have B := split c z m (n-m)
  rw [Nat.add_sub_of_le l] at B
  have f := norm_pos_iff.mp (pos_of_mul_pos_right (one_pos.trans_le v) (loss_pos _ _).le)
  have E : response c z n = response c ((quad c)^[m] z) (n-m) +
      mulAt c z n * (response c z m / mulAt c z m) := by
    rw [B.2,B.1]
    field_simp
  have G := debit _ _ _ _ _ (ratio_bound s e u H) E v
  unfold param phase diskMass
  rw [← iterate_add_apply,Nat.sub_add_cancel l]
  split_ifs <;> simp_all only [one_mul,zero_mul,mul_zero,add_zero,le_refl]
end Tube

end
end MandelbrotArea.Periods.Backward
