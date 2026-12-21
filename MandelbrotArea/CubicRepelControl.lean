module

public import MandelbrotArea.CubicRepelPowers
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
# Displacement and multiplier bounds at the proposed common point
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Repel

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


open QuadTransfer.Bands.Test
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Surgery.FlightPressure.Chart.Plane
open Punctured.Moment Exchange Exchange.Duration Exchange.Duration.Duo Exchange.Duration.Duo.Revisit
open Punctures.Contacts
open Gap
variable {T θ γ : ℝ} {ι : Type} {I J U₀ V₀ K₀ : ι → ℕ}

open Revisit.Separator.WeakReturn
open Rescaling Rescaling.Span Schottky
open Surgery.FlightPressure

variable {𝒰 : Ultrafilter ι}
open Surgery.FlightWindow
open Punctured
variable {N : ℕ} {d μ : ℝ}
open Gap.Rotor Gap.RigidReturn.Extension Gap.RigidReturn.Sweep.NearlyNeutral
variable {h J₀ : ℕ} {ρ ν : ℝ}

open Gap.RigidReturn.Sweep
variable {M₀ : ℕ}

public lemma shift (a : Backward.Inverse c y z q R) (u : 0 < R)
    (b : ‖mulAt c z q‖ ≤ 2) (v : dist x z < R/16) :
    dist ((quad c)^[q] x) y ≤ 8*dist x z := by
  have A : (quad c)^[q] z = y := by
    obtain ⟨g,h,r⟩ := a
    rw [← r]
    simpa using h.solves 0 origin
  have E : MapsTo ((quad c)^[q]) (ball z (R/8))
      (closedBall ((quad c)^[q] z) R) := by
    intro w p
    rw [mem_closedBall,A]
    exact (Rotor.range a b (mem_ball.mp p)).1.le
  have Q := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((iterate_entire c q).differentiableOn.mono (subset_univ _)) E
    (mem_ball.mpr (show dist x z < R/8 by linarith))
  rw [A,show R/(R/8) = 8 by field_simp] at Q
  exact Q

public lemma control (s : InfiniteReturns c) (h : Base c k L)
    (a : 0 < α) (p : 0 < d) (b : d ≤ 1) (v : d ≤ α/32)
    (U : Rotor.Balanced c k i m L (T+1) κ d α)
    (u : dist (critical m c) x ≤ d*L^2) :
    dist ((quad c)^[i-m] x) x ≤ (9+8*(T+1))*d*L^2 ∧
    α*dist (mulAt c x (i-m)) (mulAt c (critical m c) (i-m)) ≤ 544*d := by
  have P := h.pos
  have Z : dist x (critical m c) < α*L^2/16 := by
    linarith only [u,dist_comm x (critical m c),mul_le_mul_of_nonneg_right v (sq_nonneg L),
      mul_pos a (sq_pos_of_pos P)]
  have J := (U.ratio s).1
  have C : ‖mulAt c (critical m c) (i-m)‖ ≤ 2 := by linarith
  have V := shift U.inverse (by positivity) C Z
  have F := NearlyNeutral.slope (by positivity) U.inverse C Z
  have D := U.move.trans (mul_le_mul (mul_le_mul_of_nonneg_left U.low
    (by norm_num : (0:ℝ) ≤ 8)) U.point dist_nonneg (by positivity))
  constructor
  · linarith only [u,V,D,dist_comm x (critical m c),dist_comm (critical m c) (critical i c),
      dist_triangle ((quad c)^[i-m] x) (critical i c) (critical m c),
      dist_triangle ((quad c)^[i-m] x) (critical m c) x]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos P)
  linarith only [F,u,dist_comm x (critical m c)]
end Repel

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
