module

public import MandelbrotArea.FaberCancel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Exact Green integral for different principal parts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w a b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

@[expose] public def mainTerm (d m : ℕ) (r : ℝ) : ℂ :=
  (m:ℂ)*0^(d-m)/((r:ℂ)^2)^d

public theorem transfer (p : 0 < R) (l : m ≤ d) (o : 0 < m)
    (a : AnalyticOnNhd ℂ u (closedBall 0 R))
    (b : AnalyticOnNhd ℂ v (closedBall 0 R))
    (g : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ 1 f z)
    (e : ∀ z ∈ sphere 0 R, f z = form (singular d u) (singular m v) z) :
    (∫ z in ball (0:ℂ) R, bar f z) - (∫ z in ball (0:ℂ) R, bar (form u v) z) =
      (2*π) • (-mainTerm d m R) := by
  let U (z : ℂ) := (z^d*(z*deriv v z)-(m:ℂ)*z^(d-m))/((R:ℂ)^2)^d
  let V (z : ℂ) := -(m:ℂ)*z^m*u z/((R:ℂ)^2)^m
  have A : AnalyticOnNhd ℂ U (closedBall 0 R) := by
    intro z y
    exact (((analyticAt_id.fun_pow _).mul (analyticAt_id.mul (b z y).deriv)).sub
      (analyticAt_const.mul (analyticAt_id.fun_pow _))).div_const
  have B : AnalyticOnNhd ℂ V (closedBall 0 R) := by
    intro z y
    exact ((analyticAt_const.mul (analyticAt_id.fun_pow _)).mul (a z y)).div_const
  have E (z) (y : z ∈ sphere 0 R) :
      z*f z-z*form u v z = U z+conj (V z)+0 := by
    rw [e z y]
    exact boundary_terms y p l (b _ (sphere_subset_closedBall y))
  rw [compare p.le g (fun z h ↦ form_cont (a z h) (b z h)) A B E]
  simp [U,V,mainTerm,zero_pow o.ne',neg_div]
end
end MandelbrotArea.Faber
