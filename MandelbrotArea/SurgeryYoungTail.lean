module

public import MandelbrotArea.SurgeryYoungPhase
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
# Derivative ratios of all tails throughout the parameter disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Young

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}
variable {η τ H K T μ α β ρ : ℝ}
variable {A₁ : ℕ → ℂ → ℂ} {J : ℕ → ℕ → ℝ}

public theorem Tube.slope (T : Tube c n R L ρ) (s : InfiniteReturns c)
    (d : dist a c ≤ L) (b : i ≤ n) :
    ‖tail n i a‖*(ρ*‖dyn c i‖) ≤ 2*‖dyn c n‖ := by
  have g := T.thickness
  have r := T.pos
  have u := norm_pos_iff.mpr (s.nonzero i)
  have p : 0 < ρ*(R*‖dyn c i‖) := by positivity
  have W : MapsTo ((quad a)^[n-i]) (ball (critical i a) (ρ*(R*‖dyn c i‖)))
      (closedBall ((quad a)^[n-i] (critical i a)) (2*(R*‖dyn c n‖))) := by
    intro z y
    have x := T.move s d b (mem_ball.mp y).le
    have f := T.move s d b (z:=critical i a) (by rw [dist_self];exact p.le)
    rw [← dist_eq_norm] at x f
    exact mem_closedBall.mpr ((dist_triangle_right _ _ (Shadow.line c a n)).trans
      (by linarith only [x,f]))
  have H := (le_div_iff₀ p).mp (Complex.norm_deriv_le_div_of_mapsTo_ball
    ((iterate_entire a (n-i)).mono (subset_univ _)).differentiableOn W p)
  rw [Shadow.derivative] at H
  apply le_of_mul_le_mul_left _ r
  linarith only [H]

public lemma successor (a : ℂ) (b : i ≤ n) :
    tail (n+1) i a = 2*critical n a * tail n i a := by
  rw [tail,tail,show n+1-i = n-i+1 by omega,product,Nat.add_sub_of_le b]
end Young

end
end MandelbrotArea.Periods.Surgery
