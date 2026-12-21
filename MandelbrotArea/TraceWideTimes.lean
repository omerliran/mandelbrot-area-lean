module

public import MandelbrotArea.TraceWideDepth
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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Two waiting times and a strict entry estimate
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
namespace Wide
open Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

public lemma small (u : 0 < h) (a : 64 ≤ j) :
    2*(6:ℝ)^(20*h)*(scale h)^j ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (scale_pos h).le (scale_le h) a) (by positivity)) ?_
  rw [scale,inv_pow,← pow_mul,← div_eq_mul_inv,div_le_one (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by norm_num : (0:ℝ) ≤ 6) (show (6:ℝ) ≤ 2^3 by norm_num) (20*h)) (by norm_num)) ?_
  rw [← pow_mul,← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

public lemma unique_visit (u : 0 < h) (s : Free c z) (e : ‖c‖ ≤ 3)
    (l : i < depth h) (m : j < depth h)
    (a : ‖(quad c)^[i] z‖ ≤ (scale h)^4096)
    (b : ‖(quad c)^[j] z‖ ≤ (scale h)^4096) : i = j := by
  have P : 2*(6:ℝ)^(depth h)*(scale h)^4096 ≤ 1 := by
    rw [scale,inv_pow,← pow_mul,← div_eq_mul_inv,div_le_one (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 6) (show (6:ℝ) ≤ 2^3 by norm_num) _) (by norm_num)) ?_
    rw [← pow_mul,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by unfold depth; omega)
  have p := pow_pos (scale_pos h) 4096
  have H := Loose.quiet s p (show ‖(quad c)^[i] z‖ ≤ 2*(scale h)^4096 by linarith) e P (depth h)
  exact spacing H (by omega) l.le m.le (by linarith only [a,p]) (by linarith only [b,p])
    ((Nat.div_eq_of_lt l).trans (Nat.div_eq_of_lt m).symm)

public theorem entry_loss : ∀ᶠ h : ℕ in atTop, ∀ {c z : ℂ} {j m : ℕ},
    Free c z → ‖c‖ ≤ 3 → Confined c z (depth h) → m ≤ depth h → 64 ≤ j →
    Clear c z m ((scale h)^j) → ‖(quad c)^[m] z‖ ≤ (scale h)^j →
    1 < loss h j * ‖mulAt c z m‖ := by
  filter_upwards [room (12*32^52),room 1,eventually_gt_atTop 0] with h C B u
  intro c z j m s e g v a H D
  have p := pow_pos (scale_pos h) j
  rw [loss,div_mul_eq_mul_div,one_lt_div p]
  rcases m.eq_zero_or_pos with rfl|l
  · simpa [mulAt,orbit] using
      (pow_le_one₀ (n:=j) (scale_pos h).le (scale_le h)).trans_lt B
  have Q := Loose.quiet s p (show ‖(quad c)^[m] z‖ ≤ 2*(scale h)^j
    by linarith only [D,p]) e (small u a) m
  have P : (posts c ((scale h)^j) m).card ≤ 52 := by
    have f : 0 < 20*h := by omega
    have w : m < 52*(20*h) := by unfold depth at v;omega
    exact (Q.count f).trans ((Nat.div_lt_iff_lt_mul f).mpr w).le
  refine (Loose.entry s p H D (start g) l).trans_lt ?_
  exact mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32) P) (by norm_num)).trans_lt C)
    (Loose.nonzero p H)
end Wide
end Tube

end
end MandelbrotArea.Periods.Backward
