module

public import MandelbrotArea.TraceLooseVisits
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
# Accounting for the first square of an excursion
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
namespace Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {T : ℕ}

/-- At a visit starting and ending within radius r, Koebe is
applied after the initial square. The quantity lost is a ratio
of the starting radius to the test radius. -/
public lemma first_factor (s : Free c z) (a : 0 < r) (u : ‖z‖ ≤ r)
    (v : ‖(quad c)^[n+1] z‖ ≤ r) (h : Clear c (quad c z) n r) :
    ‖z‖ ≤ 16*32^(posts c r n).card * r * ‖mulAt c z (n+1)‖ := by
  let p := (posts c r n).card
  have Z : ‖(quad c)^[0] z‖ ≤ 2*r := by simpa using
    (show ‖z‖ ≤ 2*r by linarith)
  rw [iterate_succ_apply] at v
  obtain ⟨g,U,w⟩ := inverse (s.shift 1) a h v
  have P : r/32^p ≤ r := div_le_self a.le (one_le_pow₀ (by norm_num))
  obtain ⟨y,b,d⟩ := miss_of_untrapped U P v (s.untrapped a Z n)
  have B := (show Sheet g from ⟨U.ana,U.inj⟩).quarter b
  have E : dist (g 0) y ≤ 8*r^2 := by
    have e : dist (g 0) c = ‖z‖^2 := by
      rw [w,iterate_one,quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    linarith only [d,e,dist_triangle_right (g 0) y c,
      pow_le_pow_left₀ (norm_nonneg _) u 2,sq_nonneg r]
  have L : ‖deriv g 0‖ ≤ 32*r^2 := by linarith only [B,E]
  have M := U.slope Charts.center_mem
  rw [w] at M
  have T : r/32^p ≤ ‖mulAt c (quad c z) n‖ * (32*r^2) := by
    rw [← M]
    exact mul_le_mul_of_nonneg_left L (norm_nonneg _)
  rw [div_le_iff₀ (by positivity)] at T
  have Q : 1 ≤ 32*r*32^p * ‖mulAt c (quad c z) n‖ := by
    apply le_of_mul_le_mul_left _ a
    linarith only [T]
  rw [Nat.add_comm n 1,chain,step,show mulAt c z 0 = 1 from rfl,norm_one,
    iterate_zero_apply,iterate_one]
  unfold p at Q
  linarith only [mul_le_mul_of_nonneg_right Q (norm_nonneg z)]
end Loose
end Tube

end
end MandelbrotArea.Periods.Backward
