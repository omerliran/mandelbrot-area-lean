module

public import MandelbrotArea.FaberExchangeOdd
public import MandelbrotArea.FaberShiftAll
public import MandelbrotArea.FaberProfileIdentity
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
# Mixed Parseval on smaller circles with summable full coefficients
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

public lemma square (a : Expansion P B d) : Summable (fun i ↦ ‖coeff B i‖^2) := by
  apply a.identity.summable.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (d+1)] with i h
  have e : (d:ℝ)+1 ≤ i := by exact_mod_cast h
  rw [Real.norm_of_nonneg (sq_nonneg _),work]
  exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)

public lemma paired (a : Expansion P B d) (b : Expansion Q F m) :
    Summable (fun i ↦ coeff B i * conj (coeff F i)) := by
  apply ((square a).add (square b)).of_norm_bounded
  intro i
  rw [norm_mul,RCLike.norm_conj]
  nlinarith only [sq_nonneg ‖coeff B i‖,sq_nonneg ‖coeff F i‖,
    sq_nonneg (‖coeff B i‖-‖coeff F i‖)]

@[expose] public def avg (B F : ℂ → ℂ) (r : ℝ) :=
  circleAverage (fun z ↦ B z * conj (F z)) 0 r

public lemma disk (a : Expansion P B d) (b : Expansion Q F m) (h : 0 ≤ R) (e : R < 1) :
    HasSum (fun i ↦ coeff B i * conj (coeff F i) * ((R:ℂ)^2)^i) (avg B F R) := by
  rw [avg,← dilate]
  refine (cross (disk_series a.regular h e) (disk_series b.regular h e)).congr_fun fun i ↦ ?_
  rw [map_mul,map_pow,Complex.conj_ofReal,pow_right_comm (R:ℂ) 2]
  ring
end Hardy
end
end MandelbrotArea.Faber
