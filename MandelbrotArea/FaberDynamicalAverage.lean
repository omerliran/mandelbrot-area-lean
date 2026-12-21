module

public import MandelbrotArea.FaberDynamicalExterior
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

/-!
# Computing angular means by a countable sum of nonnegative continuous functions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Dynamical

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

@[expose] public def captured (z : ℂ) := ∑' m, term m z

public lemma capture_eq (u : z ∈ punctured) : captured z = 1-deficit z :=
  (exterior_series u).tsum_eq

public lemma angular_continuous (p : 0 < R) (q : R < 1) (m : ℕ) :
    Continuous (fun θ ↦ term m (circleMap 0 R θ)) := by
  have A := (expansion (m+1)).regular.continuousOn.comp_continuous
    (continuous_circleMap 0 R) (fun θ ↦ (on_sphere p q (circleMap_mem_sphere 0 p.le θ)).1)
  exact continuous_const.mul (A.norm.pow 2)

public lemma capture_integrable (p : 0 < R) (q : R < 1) : CircleIntegrable captured 0 R := by
  rw [circleIntegrable_def,intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by positivity : (0:ℝ) ≤ 2*π)]
  have e : Measurable (fun θ ↦ captured (circleMap 0 R θ)) :=
    Measurable.tsum (fun m ↦ (angular_continuous p q m).measurable)
  refine Integrable.mono' (integrableOn_const (C:=(1:ℝ)) (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)) e.aestronglyMeasurable
    (Eventually.of_forall fun θ ↦ ?_)
  have u := on_sphere p q (circleMap_mem_sphere 0 p.le θ)
  rw [capture_eq u,Real.norm_of_nonneg (sub_nonneg.mpr (bounds u).2)]
  exact sub_le_self _ (bounds u).1

public theorem mean_sum (p : 0 < R) (q : R < 1) :
    HasSum (fun m ↦ circleAverage (term m) 0 R) (circleAverage captured 0 R) := by
  let F (m : ℕ) (θ : ℝ) := term m (circleMap 0 R θ)
  have t : (0:ℝ) ≤ 2*π := by positivity
  have a := capture_integrable p q
  rw [circleIntegrable_def,intervalIntegrable_iff_integrableOn_Ioc_of_le t] at a
  have e : HasSum (fun m ↦ ∫ θ in Ioc (0:ℝ) (2*π), F m θ)
      (∫ θ in Ioc (0:ℝ) (2*π), captured (circleMap 0 R θ)) := by
    have b (θ : ℝ) := (exterior_series (on_sphere p q
      (circleMap_mem_sphere 0 p.le θ))).summable
    exact hasSum_integral_of_dominated_convergence (F:=F) F
      (fun m ↦ (angular_continuous p q m).aestronglyMeasurable)
      (fun m ↦ Eventually.of_forall fun θ ↦ (Real.norm_of_nonneg (term_pos m _)).le)
      (Eventually.of_forall b) a (Eventually.of_forall fun θ ↦ (b θ).hasSum)
  simp only [Real.circleAverage_def,intervalIntegral.integral_of_le t,smul_eq_mul]
  exact e.mul_left _
end Dynamical
end
end MandelbrotArea.Faber
