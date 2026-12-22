module

public import MandelbrotArea.FaberHardyAbel
public import MandelbrotArea.FaberHardyRim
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
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

public import Ray.Multibrot.Tail
public import Ray.Koebe.Gronwall
public import Ray.Multibrot.RayBound
public import Ray.Multibrot.Rinv
public import Ray.Dynamics.Postcritical
public import Ray.Multibrot.Postcritical
public import MandelbrotArea.RayMotion

import Mathlib.Analysis.Normed.Group.Tannery

public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Boundary Parseval for arbitrary polynomial traces
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Hardy
open Harmonic Exchange
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {a t y : ℂ} {p : ℝ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

public theorem edge_integral (a : Expansion P B d) (b : Expansion Q F m) :
    Tendsto (fun r ↦ ∫ θ in angles, B (circleMap 0 r θ)*conj (F (circleMap 0 r θ)))
      (𝓝[<] 1) (𝓝 (∫ θ in angles, edge P d θ*conj (edge Q m θ))) := by
  obtain ⟨K,u⟩ := edge_bounded a
  obtain ⟨L,v⟩ := edge_bounded b
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun r θ ↦ B (circleMap 0 r θ)*conj (F (circleMap 0 r θ))) (fun _ ↦ K*L) ?_ ?_
    (integrableOn_const (by rw [angles,Real.volume_Ioo];exact ENNReal.ofReal_ne_top)) ?_
  · filter_upwards [Dynamical.radii] with r h
    exact ((continuous_circle a h.1 h.2).mul
      (Complex.continuous_conj.comp (continuous_circle b h.1 h.2))).aestronglyMeasurable
  · filter_upwards [near_edge] with r h
    exact Eventually.of_forall fun θ ↦ by
      rw [norm_mul,RCLike.norm_conj]
      exact mul_le_mul (u _ h.1 h.2 _) (v _ h.1 h.2 _) (_root_.norm_nonneg _)
        ((_root_.norm_nonneg _).trans (u _ h.1 h.2 θ))
  · filter_upwards [edge_limit a,edge_limit b] with θ h t
    exact h.mul ((Complex.continuous_conj.tendsto _).comp t)

public theorem parseval (a : Expansion P B d) (b : Expansion Q F m) :
    (∫ θ in angles, edge P d θ*conj (edge Q m θ)) =
      (2*π:ℝ) • ∑' i, coeff B i * conj (coeff F i) := by
  apply tendsto_nhds_unique (edge_integral a b)
  exact ((full a b).const_smul (2*π:ℝ)).congr' (Eventually.of_forall fun r ↦
    (angular (fun z ↦ B z * conj (F z)) r).symm)
end Hardy
end
end MandelbrotArea.Faber
