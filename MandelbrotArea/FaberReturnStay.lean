module

public import MandelbrotArea.FaberHarmonicSaturation
public import MandelbrotArea.CenterProducts
public import MandelbrotArea.DistortionMean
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
# A small critical return keeps the two orbit segments in a bounded disk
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

public lemma forward (c : ℂ) (i : ℕ) :
    ‖critical i c‖^2 ≤ ‖critical (i+1) c‖ + ‖c‖ := by
  rw [← norm_pow]
  have g := norm_sub_le (critical i c^2 + c) c
  rw [show critical i c^2 + c - c = critical i c^2 by ring] at g
  exact g

public lemma near (u : ‖critical n c‖ ≤ 1) : ‖c‖ ≤ 2 := by
  by_contra! w
  have e (i : ℕ) : ‖c‖ ≤ ‖critical i c‖ := by
    induction i with
    | zero => exact le_rfl
    | succ i h => nlinarith [forward c i]
  linarith [e n]

public lemma escape (v : ‖c‖ ≤ 2) (t : 3 < ‖critical i c‖) (n : ℕ) :
    ‖critical i c‖ + 2 ≤ ‖critical (n+1+i) c‖ := by
  induction n with
  | zero =>
    rw [show 0+1+i=i+1 by omega]
    nlinarith [forward c i]
  | succ n h =>
    rw [show n+1+1+i=n+1+i+1 by omega]
    nlinarith [forward c (n+1+i)]

public lemma comparison (v : ‖c‖ ≤ 2) (h : ‖critical (n+1+i) c - critical i c‖ ≤ 1) :
    ‖critical i c‖ ≤ 3 ∧ ‖critical (n+1+i) c‖ ≤ 4 := by
  have y := (norm_sub_norm_le ..).trans h
  by_cases t : ‖critical i c‖ ≤ 3
  · exact ⟨t,by linarith⟩
  linarith [escape v (lt_of_not_ge t) n]

public lemma next (v : ‖c‖ ≤ 2) (h : ‖critical (n+1+i) c - critical i c‖ ≤ 1) :
    ‖critical (n+1+(i+1)) c - critical (i+1) c‖ ≤
      16 * ‖critical (n+1+i) c - critical i c‖ := by
  have g := comparison v h
  rw [← add_assoc,critical,critical,add_sub_add_right_eq_sub,sq_sub_sq,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (_root_.norm_nonneg _)
  exact (norm_add_le _ _).trans (by linarith [g.1,g.2])

@[expose] public def target (k : ℕ) := (1/4:ℝ)^k

public lemma positive (k : ℕ) : 0 < target k := by unfold target; positivity

public lemma small (k : ℕ) : target k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)
end Return
end
end MandelbrotArea.Faber
