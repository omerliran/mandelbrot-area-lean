module

public import MandelbrotArea.FaberDynamicalPole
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

/-!
# Substitution of the square in a Taylor series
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

public lemma compose_square (u : AnalyticAt ℂ f 0) (j : ℕ) :
    coeff (fun z : ℂ ↦ f (z^2)) j = if 2 ∣ j then coeff f (j/2) else 0 := by
  induction j using Nat.strong_induction_on generalizing f with
  | h j ih =>
    cases j with
    | zero => simp [Reversion.zero]
    | succ j =>
      have p : (fun z : ℂ ↦ f (z^2)) = fun z ↦ f 0 + z^2*(dslope f 0) (z^2) := by
        funext z
        have s := sub_smul_dslope f 0 (z^2)
        rw [sub_zero,smul_eq_mul] at s
        rw [s,add_sub_cancel]
      have v : AnalyticAt ℂ (fun z : ℂ ↦ dslope f 0 (z^2)) 0 :=
        u.dslope.comp_of_eq (analyticAt_id.fun_pow 2) (by norm_num)
      have t : coeff (fun _ ↦ f 0) (j+1) = 0 := by
        simp [coeff,iteratedDeriv_const]
      rw [p,coeff_add analyticAt_const
        (show AnalyticAt ℂ (fun z : ℂ ↦ z^2*dslope f 0 (z^2)) 0 from
          (analyticAt_id.fun_pow 2).fun_mul v),t,zero_add,coeff_shift v]
      by_cases x : 2 ≤ j+1
      · rw [ite_eq_left x,ih _ (by omega) u.dslope,Reversion.divided u,
          show (j+1-2)/2+1 = (j+1)/2 by omega]
        simp only [show (2 ∣ j+1-2) ↔ (2 ∣ j+1) by omega]
      rw [ite_eq_right x,ite_eq_right (by omega)]
end Dynamical
end
end MandelbrotArea.Faber
