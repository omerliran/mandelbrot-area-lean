module

public import MandelbrotArea.CubicCarveSegment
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

/-!
# Delay from returns with bounded exit derivative
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Trimmed

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}


variable {θ : ℝ}

/-- Only returns that have a bounded exit derivative influence the
initial time. The bound is independent of the multiplier rate. -/
public theorem window (d : Carve.Budget C) (p : 0 < r)
    (u : 0 < θ) (h : θ ≤ 1)
    (t : ∀ j : ℕ, j+1 < m → ‖critical j c‖ < 16384*r →
      65536*limit C < ‖dyn c (j+1)‖) : OrbitPower.Delay c m (r^2) θ := by
  have H : 1 ≤ limit C := by unfold limit; linarith only [d.1]
  constructor
  · rintro (_|j) P l b
    · omega
    by_contra! z
    rw [Gap.square_distance] at l
    have f : ‖critical j c‖ < 16384*r :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith only [l,sq_pos_of_pos p])
    have a : ‖dyn c (j+1)‖ ≤ 1 := by
      unfold Rate.speed at b
      simpa only [one_mul] using
        ((div_le_iff₀ (pow_pos u _)).mp b).trans
          (mul_le_mul_of_nonneg_left (pow_le_one₀ u.le h (n:=j+1)) zero_le_one)
    linarith only [t j z f,H,a]
  rintro k (_|n) K s e B l W V J Y
  · omega
  obtain ⟨j,y,b,_,w⟩ := segment d s e (by norm_num : (1:ℝ) ≤ 2) B V J
    (Rate.compare_speed s e.le (by norm_num) Y)
  rw [Gap.square_distance] at W
  have F : ‖critical n c‖ ≤ 2*r :=
    le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
      (by linarith only [W,sq_nonneg r])
  have z : ‖critical j c‖ < 16384*r := by
    linarith only [b,mul_le_mul_of_nonneg_right l (norm_nonneg (critical n c)),F]
  refine le_trans (le_of_not_gt fun a ↦ ?_) y
  linarith only [w,t j a z,mul_le_mul_of_nonneg_right l (zero_le_one.trans H)]
end Trimmed

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
