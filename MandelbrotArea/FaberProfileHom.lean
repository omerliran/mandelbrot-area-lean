module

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
/-!
# Taylor expansion as a ring homomorphism on analytic functions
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
namespace Profile
open Periods.RadialSum.TracePair.Rotation
open Real (circleAverage)

variable {B F W : ℂ → ℂ} {L p q : ℕ} {Y : ℕ → ℝ}

open Periods.Susceptibility (atOrigin origin_one origin_mul origin_scale)

@[expose] public def analyticRing (z : ℂ) : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f z}
  mul_mem' h k := AnalyticAt.mul h k
  one_mem' := analyticAt_const
  add_mem' h k := AnalyticAt.add h k
  zero_mem' := analyticAt_const
  neg_mem' h := AnalyticAt.neg h

@[expose] public def taylor : analyticRing 0 →+* PowerSeries ℂ where
  toFun f := atOrigin f.val
  map_one' := origin_one
  map_mul' f g := origin_mul f.property g.property
  map_zero' := by
    have e := origin_scale (analyticAt_const (𝕜:=ℂ) (x:=(0:ℂ)) (v:=(1:ℂ))) 0
    simpa only [zero_mul,map_zero] using! e
  map_add' f g := by
    apply PowerSeries.ext
    intro j
    rw [map_add]
    simpa only [atOrigin,PowerSeries.coeff_mk] using!
      (show coeff (fun z ↦ f.val z + g.val z) j = _ from
        coeff_add (f:=f.val) (g:=g.val) f.property g.property j)

public lemma taylor_const (a : ℂ) :
    atOrigin (fun _ ↦ a) = PowerSeries.C a := by
  simpa only [mul_one,origin_one] using
    origin_scale (analyticAt_const (𝕜:=ℂ) (x:=(0:ℂ)) (v:=(1:ℂ))) a

public lemma taylor_id : atOrigin id = PowerSeries.X := by
  apply PowerSeries.ext
  intro j
  have a : (fun x : ℂ ↦ x^1) = id := funext fun x ↦ pow_one x
  rw [← a,atOrigin,PowerSeries.coeff_mk,coeff,iteratedDeriv_fun_pow_zero,
    PowerSeries.coeff_X]
  split
  · next h => subst j;simp
  simp_all
end Profile
end
end MandelbrotArea.Faber
