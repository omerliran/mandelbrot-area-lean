module

public import MandelbrotArea.SurgeryMeanReturnChart
public import MandelbrotArea.SurgeryMeanReturnMean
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
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Uniform witnesses on a prescribed scale at every center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace MeanReturn
open Real (circleAverage)
open CircuitJet
open JetCut
open scoped Classical
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- A witness can be placed close to every center. Its normalized radius
is independent of the period and the parameter. -/
public theorem promise (H : ↑components) (p : 0 < R) (u : R * jac H = 1/32) :
    ∃ x : ℂ, dist x (central H).val = R/128 ∧ Signal x R (period H) ∧
      ∀ k : ℕ, ∀ z ∈ ball x (2*R), ‖dyn z (period H*k)‖ ≤ 64 := by
  obtain ⟨x,d,b,v⟩ := steep H (show 0 < R/128 by positivity)
  have j := jac_pos H
  have a : 4*R = 1/(8*jac H) := (eq_div_iff (by positivity)).mpr (by linarith)
  have h (k : ℕ) (z : ℂ) (s : z ∈ ball x (2*R)) : ‖dyn z (period H*k)‖ ≤ 64 := by
    apply all_multiples
    rw [mem_ball,← a]
    linarith [mem_ball.mp s,dist_triangle z x (central H).val]
  refine ⟨x,d,⟨by linarith,?_,mean p ?_⟩,h⟩
  · linarith
  · intro z t
    simpa only [Nat.mul_one] using h 1 z (ball_subset_ball (by linarith : R ≤ 2*R) t)
end MeanReturn

end
end MandelbrotArea.Periods.Surgery
