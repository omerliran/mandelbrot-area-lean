module

public import MandelbrotArea.FaberNoiseFast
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
# Choice of scale for a separated pair of iterate indices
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

@[expose] public def gap (i k : ℕ) := (Return.target k)^4 / degree i
@[expose] public def radius (i k : ℕ) (R : ℝ) := R*(1-gap i k)

public lemma tiny (h : 3 ≤ k) : Return.target k ≤ 1/64 :=
  (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num) h).trans_eq
    (by norm_num)

public lemma degree_one (i : ℕ) : 1 ≤ degree i := by
  rw [degree,Nat.cast_pow,Nat.cast_ofNat]
  exact one_le_pow₀ (by norm_num)

public lemma gap_pos (i k : ℕ) : 0 < gap i k :=
  div_pos (pow_pos (positive k) 4) (degree_pos i)

public lemma gap_le (i : ℕ) (h : 3 ≤ k) : gap i k ≤ 1/4 := by
  calc
    _ ≤ Return.target k ^ 4 :=
      div_le_self (pow_nonneg (positive k).le 4) (degree_one _)
    _ ≤ (1/64:ℝ) ^ 4 := pow_le_pow_left₀ (positive _).le (tiny h) _
    _ ≤ _ := by norm_num

public lemma separate (h : 3 ≤ k) (p : 3/4 < R) (i : ℕ) :
    1/2 ≤ radius i k R ∧ radius i k R < R := by
  rw [radius]
  have a : 0 < R := by linarith
  exact ⟨by nlinarith [gap_le i h],mul_lt_of_lt_one_right a (sub_lt_self _ (gap_pos i k))⟩

public lemma power_five (k : ℕ) : degree (10*k) * (Return.target k)^5 = 1 := by
  rw [degree,Nat.cast_pow,Nat.cast_ofNat,Return.target,pow_mul,pow_right_comm (1/4:ℝ) k 5,
    ← mul_pow]
  norm_num

public lemma degree_prod (u : i+10*k ≤ j) :
    1 ≤ degree j * gap i k * Return.target k := by
  have b : degree i * degree (10*k) ≤ degree j := by
    rw [degree,degree,degree,← Nat.cast_mul,← pow_add]
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) u)
  have l := degree_pos i
  have t : 1 = degree i * degree (10*k) * gap i k * Return.target k := by
    rw [← power_five k,gap]
    field_simp
  exact t.le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right b (gap_pos _ _).le) (positive _).le)

public lemma power_estimate (p : 0 ≤ r) (q : r ≤ 1-s) (b : 0 < s) (u : 1 ≤ degree j*s*R)
    (a : 0 ≤ R) : r^(2^j) ≤ R := by
  have e := one_add_mul_le_pow (show -2 ≤ s by linarith only [b]) (2^j)
  have t := mul_le_mul_of_nonneg_right q (show 0 ≤ 1+s by linarith only [b])
  have g : r*(1+s) ≤ 1 := t.trans (by nlinarith [sq_nonneg s])
  have m := pow_le_one₀ (mul_nonneg p (show 0 ≤ 1+s by linarith only [b])) g (n:=2^j)
  rw [mul_pow] at m
  have y : 1 ≤ (1+s)^(2^j) * R := by
    refine u.trans (mul_le_mul_of_nonneg_right ?_ a)
    exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans e
  calc
    _ ≤ r^(2^j)*((1+s)^(2^j)*R) := le_mul_of_one_le_right (pow_nonneg p _) y
    _ ≤ R := by rw [← mul_assoc]; exact mul_le_of_le_one_left a m
end Noise
end
end MandelbrotArea.Faber
