module

public import MandelbrotArea.FaberRadicalOff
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

public import Mathlib.Analysis.Real.Pi.Wallis

/-!
# Exact evaluation of the arrays on all positive Taylor degrees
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
namespace Bernoulli
open Harmonic Exchange
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {a t y : ℂ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

open Hardy Lacunary
open Grunsky (plan canonical)
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
open PowerSeries
variable {U V W : PS}

public lemma peel {v : ℕ × ℕ → ℂ} {x y : ℂ} (a : HasSum v x)
    (b : HasSum (fun k ↦ v (k,0)) y) :
    HasSum (fun w : ℕ × ℕ ↦ v (w.1,w.2+1)) (x-y) := by
  have i : Injective (fun w : ℕ × ℕ ↦ (w.1,w.2+1)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp
  have h := a.summable.comp_injective i
  apply h.hasSum_iff.mpr
  rw [h.tsum_prod]
  have e := a.summable.prod.hasSum_iff.mpr (a.summable.tsum_prod.symm.trans a.tsum_eq)
  apply HasSum.tsum_eq
  refine (e.sub b).congr_fun fun k ↦ ?_
  rw [(a.summable.prod_factor k).tsum_eq_zero_add,add_sub_cancel_left]
  rfl

public theorem positive (j l : ℕ) :
    HasSum (fun w : ℕ × ℕ ↦ Hardy.entry w.1 l (w.2+1) *
        conj (Hardy.entry j w.1 (w.2+1))) (bilinear j l:ℂ) := by
  let v (w : ℕ × ℕ) := Hardy.entry w.1 l w.2 * conj (Hardy.entry j w.1 w.2)
  let a : ℝ := if l=j then 1 else 0
  have h : HasSum v (a:ℂ) := by
    simpa only [a,v,Nat.add_zero,eq_self_iff_true,and_true,
      apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero] using Hardy.array j l 0
  have q : HasSum (fun k ↦ v (k,0)) ((a-bilinear j l:ℝ):ℂ) := by
    refine (Complex.hasSum_ofReal.mpr (low j l)).congr_fun fun k ↦ ?_
    dsimp only [v]
    rw [cauchy,cauchy,Complex.conj_ofReal,Complex.ofReal_mul,mul_comm]
  have t := peel h q
  rw [Complex.ofReal_sub,sub_sub_cancel] at t
  exact t
end Bernoulli
end
end MandelbrotArea.Faber
