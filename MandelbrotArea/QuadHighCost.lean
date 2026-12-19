module

public import MandelbrotArea.QuadHighSimple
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
import Mathlib.Analysis.Complex.ExponentialBounds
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

/-!
# Logarithmic transfer cost with only a high-order single-term bound
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
open Punctures Prefix Flight.Jet
namespace High
variable {α η ρ : ℝ}
@[expose] public def rateCap (N : ℕ) : ℝ := (66+2*(N:ℝ))*π

public lemma ratio_bound (a : 0 < r) (w : 40*r ≤ t) (p : 0 < d)
    (v : (r/t)^(N+1)/(2*t*d) ≤ 1) :
    48*π + 4*π*Real.log (4*t/r) + 2*π*Real.log (20*t/(r^2*d)) ≤
    rateCap N*Real.log (t/r) := by
  have b : 0 < t := by linarith only [w,a]
  have y : 40 ≤ t/r := (le_div_iff₀ a).mpr w
  have e : 1 ≤ Real.log (t/r) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith only [y,Real.exp_one_lt_three])
  have j : 4*t/r ≤ (t/r)^2 := by
    rw [mul_div_assoc,pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have l := Real.log_le_log (by positivity) j
  rw [Real.log_pow,Nat.cast_ofNat] at l
  have z : 1 ≤ (t/r)^(N+1)*(2*t*d) := by
    rw [show r/t = (t/r)⁻¹ by rw [inv_div],inv_pow,inv_eq_one_div,
      div_le_iff₀ (by positivity),one_mul,div_le_iff₀ (by positivity),mul_comm] at v
    exact v
  have x : 20*t/(r^2*d) ≤ 40*(t/r)^(N+1+2) := by
    rw [pow_add]
    field_simp
    linarith only [z]
  have f : 40*(t/r)^(N+1+2) ≤ (t/r)^(N+1+2+1) := by
    rw [pow_succ',mul_comm (40:ℝ),mul_comm (t/r)]
    exact mul_le_mul_of_nonneg_left y (by positivity)
  have g := Real.log_le_log (by positivity) (x.trans f)
  rw [Real.log_pow] at g
  push_cast at g
  unfold rateCap
  linarith only [Real.pi_pos,mul_le_mul_of_nonneg_left e Real.pi_pos.le,
    mul_le_mul_of_nonneg_left l Real.pi_pos.le,
    mul_le_mul_of_nonneg_left g Real.pi_pos.le]

end High

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
