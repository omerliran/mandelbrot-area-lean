module

public import MandelbrotArea.FaberNoiseMove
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

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Poisson

/-!
# A decorrelation inequality on every large inner circle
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
namespace Noise
open Return
open InnerProductSpace
open Harmonic
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Access
open Periods.Renorm.Julia (value_iter)
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open MeromorphicOn

open Periods (attracting attracting_open all_subset)
variable {G H : ℂ → ℝ}

public lemma averaged {U V W : ℂ → ℝ} {a b c : ℝ} (p : 0 ≤ s)
    (u : CircleIntegrable U 0 s) (v : CircleIntegrable V 0 s) (w : CircleIntegrable W 0 s)
    (h : ∀ z ∈ sphere 0 s, U z ≤ a + b*V z + c*W z) :
    circleAverage U 0 s ≤ a + b*circleAverage V 0 s + c*circleAverage W 0 s := by
  have t : CircleIntegrable (fun z ↦ a+b•V z) 0 s :=
    (circleIntegrable_const a 0 s).add (v.const_smul (a:=b))
  have m : CircleIntegrable (fun z ↦ a+b•V z+c•W z) 0 s := t.add (w.const_smul (a:=c))
  refine (Real.circleAverage_mono u m (by rw [abs_of_nonneg p];exact h)).trans_eq ?_
  rw [Real.circleAverage_fun_add (f₂:=fun z ↦ c•W z) t (w.const_smul (a:=c)),
    Real.circleAverage_fun_add (f₂:=fun z ↦ b•V z) (circleIntegrable_const ..) (v.const_smul (a:=b)),
    Real.circleAverage_const,Real.circleAverage_fun_smul,Real.circleAverage_fun_smul]
  rfl

public theorem radial (h : 3 ≤ k) (p : 3/4 < R) (q : R < 1) (u : i+10*k ≤ j) :
    circleAverage (pair k i j) 0 R ≤
      17 * span k * Return.target k + span k * circleAverage (error k j) 0 R := by
  obtain ⟨g,t⟩ := separate h p i
  have b : 0 ≤ radius i k R := by linarith only [g]
  have a := averaged b (smooth_integrable b t (pair_cont k i j q))
    (smooth_integrable b t (error_cont k j q))
    (integrated ((regular i).mono (closedBall_subset_ball q)) b t).1
    (a:=9 * span k * Return.target k) (b:=span k) (c:=toll k)
    (fun z m ↦ point_le h p q u m)
  rw [preserve b t (pair_cont k i j q),preserve b t (error_cont k j q)] at a
  have y := mul_le_mul_of_nonneg_left (earlier h p q i) (toll_pos k).le
  have e : toll k * (8 * Return.target k ^ 4) = 8*span k*Return.target k := by
    have l := positive k
    rw [toll]
    field_simp
  rw [e] at y
  linarith only [a,y]
end Noise
end
end MandelbrotArea.Faber
