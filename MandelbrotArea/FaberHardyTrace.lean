module

public import MandelbrotArea.FaberHardyMean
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
# Measurability and phase factors on the landing-angle circle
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

public lemma edge_measurable (a : Expansion P B d) :
    AEStronglyMeasurable (edge P d) (volume.restrict angles) := by
  let W (r : ℝ) (θ : ℝ) := if 0 < r ∧ r < 1 then B (circleMap 0 r θ) else 0
  have v (r : ℝ) : Continuous (W r) := by
    by_cases e : 0 < r ∧ r < 1
    · simp only [W,ite_eq_left e]
      exact continuous_circle a e.1 e.2
    simp only [W,ite_eq_right e]
    exact continuous_const
  refine aestronglyMeasurable_of_tendsto_ae (f:=W) (𝓝[<] (1:ℝ))
    (fun r ↦ (v r).aestronglyMeasurable) ?_
  exact (edge_limit a).mono fun θ h ↦ h.congr' (Dynamical.radii.mono
    fun _ e ↦ by simp only [W,ite_eq_left e])

@[expose] public def rim (j k : ℕ) := edge (plain j k) (j+k+1)
@[expose] public def spin (q : ℕ) (θ : ℝ) := circleMap 0 1 θ^q

public lemma rim_measurable (j k : ℕ) :
    AEStronglyMeasurable (rim j k) (volume.restrict angles) :=
  edge_measurable (expands j k)

public lemma unit_spin (q : ℕ) (θ : ℝ) : ‖spin q θ‖ = 1 := by
  rw [spin,norm_pow,norm_circleMap_zero,abs_one,one_pow]

public lemma rim_norm (j k : ℕ) (θ : ℝ) :
    ‖rim j k θ‖ = ‖plain j k (land θ)‖ := by
  rw [rim,edge,norm_mul,norm_pow,norm_circleMap_zero,abs_one,one_pow,one_mul]

public lemma rim_shift (j k : ℕ) (θ : ℝ) :
    rim j k θ = spin j θ * spin (k+1) θ * plain j k (land θ) := by
  rw [rim,edge,Nat.add_assoc,pow_add,spin,spin]
end Hardy
end
end MandelbrotArea.Faber
