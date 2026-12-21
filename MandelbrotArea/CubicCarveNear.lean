module

public import MandelbrotArea.CubicCarveWalk
public import MandelbrotArea.OrbitSlope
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
# Reaching the critical value in the last chart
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


public lemma distortion (h : Chart c R i f g) (w : ‖v‖ ≤ 1/2) (e : g v = c) :
    ‖dyn c i‖ * ‖deriv g 0‖ ≤ 32768*R := by
  have p : ‖v‖ < 1 := by linarith only [w]
  have s := slope_bound h.target h.bound p
  rw [← h.critical_slope (mem_ball_zero_iff.mpr p) e] at s
  have u : ‖deriv g 0‖ ≤ 8*‖deriv g v‖ := by
    have b := (recentered h.source.ana h.source.inj p).2
    have k := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖v‖)
      (show 1+‖v‖ ≤ 3/2 by linarith only [w]) 3
    linarith only [b,mul_le_mul_of_nonneg_right w (norm_nonneg (deriv g 0)),
      mul_le_mul_of_nonneg_left k (norm_nonneg (deriv g v)),norm_nonneg (deriv g v)]
  linarith only [s,mul_le_mul_of_nonneg_left u (norm_nonneg (dyn c i)),
    mul_le_mul_of_nonneg_right w (show 0 ≤ ‖dyn c i‖ * ‖deriv g v‖ by positivity)]

public theorem close (h : Chart c R i f g) (p : 0 < R) (b : 256*R ≤ ‖deriv f 0‖)
    (w : ‖z‖ ≤ 1/64) (e : ‖mulAt c (g z) i‖ * dist (g z) c ≤ R) :
    ‖critical i c‖ < 1024*R ∧ ‖dyn c i‖ ≤ 512 * ‖mulAt c (g z) i‖ := by
  have l : z ∈ disk := mem_ball_zero_iff.mpr (by linarith only [w])
  have H := h.slope l
  have a : 128*R ≤ ‖mulAt c (g z) i‖ * ‖deriv g z‖ := by
    linarith only [H,b,(near_slope h.target w).1]
  have d : 0 < ‖mulAt c (g z) i‖ := pos_of_mul_pos_left
    ((by positivity : 0 < 128*R).trans_le a) (norm_nonneg _)
  have U : ball z (1/4) ⊆ disk :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith only [w])
  have m : c ∈ ball (g z) ((1/4)*‖deriv g z‖/4) := by
    rw [mem_ball,dist_comm]
    apply lt_of_mul_lt_mul_left _ d.le
    linarith only [e,p,a]
  obtain ⟨v,t,y⟩ := koebe_quarter' (h.source.ana.mono U) (h.source.inj.mono U) m
  have j : ‖v‖ ≤ 1/2 := by
    linarith only [w,mem_ball.mp t,norm_le_norm_sub_add v z,
      dist_eq_norm v z]
  refine ⟨by rw [h.critical_value (U t) y]; exact mem_ball_zero_iff.mp (h.bound (U t)),?_⟩
  have o := distortion h j y
  have g₀ : 64*R ≤ ‖mulAt c (g z) i‖ * ‖deriv g 0‖ := by
    linarith only [a,mul_le_mul_of_nonneg_left (near_slope h.source w).2 d.le]
  apply le_of_mul_le_mul_right _ (show 0 < ‖deriv g 0‖ from
    pos_of_mul_pos_right ((by positivity : 0 < 64*R).trans_le g₀) d.le)
  linarith only [g₀,o]
end Trimmed

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
