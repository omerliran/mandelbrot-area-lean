module

public import MandelbrotArea.CubicCarveReturn
public import MandelbrotArea.GuardedDrop
public import MandelbrotArea.RimReturnGapSamples
public import MandelbrotArea.RimReturnGapFence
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
# Width from a derivative ratio at an arbitrary encounter
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Shield

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


/-- A missing mark bounds the conformal radius of the source chart. -/
public theorem narrow (h : Chart c R i f g)
    (a : ∀ z : ℂ, ‖z‖ ≤ 1/64 → dist (g z) c < τ*R^2) :
    ‖deriv g 0‖ ≤ 128*τ*R^2 := by
  have p := a 0 (by norm_num)
  have l : ball (0:ℂ) (1/64) ⊆ disk := ball_subset_ball (by norm_num)
  have F : MapsTo g (ball 0 (1/64)) (closedBall (g 0) (2*τ*R^2)) := by
    intro z m
    apply mem_closedBall.mpr
    linarith only [a z (mem_ball_zero_iff.mp m).le,p,dist_triangle_right (g z) (g 0) c]
  linarith only [Complex.norm_deriv_le_div_of_mapsTo_ball
    (h.source.ana.differentiableOn.mono l) F (by norm_num)]

/-- The marked orbit controls the width even when the shifted
position approaches the critical value. The formula includes time zero. -/
public theorem weight (h : Chart c R i f g)
    (d : 256*R ≤ ‖deriv f 0‖) (a : v ∈ disk) (e : g v = c)
    (l : i ≤ n) (w : R = 2*‖critical n c‖)
    (x₀ : (quad c)^[n-i] c ∈ g '' ball 0 (1/64)) :
    64 * R^2 * ‖dyn c (n-i)‖ ≤ ‖dyn c (n+1)‖ * ‖deriv g 0‖ := by
  have y : Visit c R 0 i f g v :=
    ⟨h,d,a,e,0,by norm_num,by rw [zero_mul]; exact dist_nonneg⟩
  obtain ⟨z,m,b⟩ := x₀
  have u : dyn c n = mulAt c (g z) i * dyn c (n-i) := by
    rw [b]
    symm
    exact (NeutralCycle.weight_add c c i (n-i)).symm.trans
      (by rw [Nat.add_sub_of_le l]; rfl)
  have o := (y.inner_slope (mem_ball_zero_iff.mp m).le).1
  have p : 0 ≤ R := w.symm ▸ (by positivity : 0 ≤ 2*‖critical n c‖)
  rw [Rescaling.critical_step,← w,u,norm_mul]
  linarith only [mul_le_mul_of_nonneg_left o (show 0 ≤ R * ‖dyn c (n-i)‖ by positivity)]
end Shield

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
