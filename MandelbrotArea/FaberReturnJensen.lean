module

public import MandelbrotArea.FaberReturnFactor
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

public import Ray.Multibrot.PotentialLower
public import Mathlib.Analysis.Complex.JensenFormula

/-!
# A shifted exterior linear factor contributes at most its Green value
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
open Periods (critical critical_entire critical_bound critical_eq)
open Real (log)
open Finset (range)
open Block Layers
open Profile
namespace Return
open Harmonic
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open MeromorphicOn

@[expose] public def meanLog (f : ℂ → ℂ) (r : ℝ) :=
  circleAverage (fun x ↦ log ‖f x‖) 0 r

public lemma incl (p : 0 < r) (q : r < 1) :
    closedBall (0:ℂ) |r| ⊆ ball (0:ℂ) 1 :=
  closedBall_subset_ball ((abs_of_pos p).trans_lt q)

public lemma linear_mean (p : 0 < r) (q : r < 1) (c : ℂ) :
    meanLog (linear c) r ≤ green c := by
  have h := (linear_analytic c).mono (incl p q)
  by_cases e : ∃ w ∈ closedBall (0:ℂ) |r|, linear c w = 0
  · obtain ⟨w,b,l⟩ := e
    obtain ⟨m,k⟩ := zero_param (incl p q b) l
    have t := (h _ b).analyticOrderAt_eq_one_of_zero_deriv_ne_zero l (simple (incl p q b) l)
    have v : linear c 0 ≠ 0 := by rw [linear_at];exact one_ne_zero
    rw [meanLog,h.circleAverage_log_norm p.ne' v,finsum_eq_single _ w]
    · rw [h.divisor_apply b,t,linear_at,norm_one,Real.log_one,add_zero,zero_sub,norm_neg,
        Real.log_mul p.ne' (inv_ne_zero (norm_ne_zero_iff.mpr m.2)),Real.log_inv,green,
        ← k,potential_param m]
      norm_num
      exact Real.log_nonpos p.le q.le
    · intro x v
      by_cases a : x ∈ closedBall (0:ℂ) |r|
      · have y : linear c x ≠ 0 := by
          intro u
          obtain ⟨i,j⟩ := zero_param (incl p q a) u
          exact v (param_inj i m (j.trans k.symm))
        rw [h.divisor_apply a,(h _ a).analyticOrderAt_eq_zero.mpr y]
        simp
      simp [a]
  push Not at e
  rw [meanLog,h.circleAverage_log_norm_of_ne_zero e,linear_at,norm_one,Real.log_one]
  exact green_nonneg c
end Return
end
end MandelbrotArea.Faber
