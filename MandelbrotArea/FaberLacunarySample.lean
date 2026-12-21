module

public import MandelbrotArea.FaberLacunaryBinomial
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
# Expansion at the first degree after the gap
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ}

open Passage

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Lacunary
open Symbol
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal


variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open Periods.RadialSum.LogMean (Schur)

open PowerSeries
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
variable {U V W G H : PS} {u₀ v₀ : ℕ → PS} {p' q L t' : ℕ}

open Periods.Susceptibility (atOrigin origin_mul)
local notation "A" => cascadeSeries 0

@[expose] public def sample (n : ℕ) (U : PS) (r t : ℕ) :=
  cf (r*shift n) (speed*U*(cascadeSeries n)^t)

public lemma sample_step (n : ℕ) (U : PS) (r t : ℕ) :
    sample n U r (t+1) =
      ∑ i ∈ range (r+1), sample n (U*layer i) (r-i) t := by
  have j : r*shift n < (r+1)*shift n := by
    rw [Nat.succ_mul]
    exact Nat.lt_add_of_pos_right (shift_pos n)
  rw [sample,pow_succ,← mul_assoc,extract _ j]
  apply Finset.sum_congr rfl
  intro i u
  have e := Nat.le_of_lt_succ (Finset.mem_range.mp u)
  have f : r*shift n = (r-i)*shift n+i*shift n := by rw [← add_mul,Nat.sub_add_cancel e]
  rw [f,piece,← mul_assoc,coeff_mul_X_pow,sample]
  congr 1
  ring

public lemma sample_odd (h : Form m U) (v : m+(j+1) = 2^n) :
    sample n U (j+1) (2*j+1) = 0 := by
  have a : (j+1)*shift n + (j+1) = 2^n*(2*j+1)+2^n := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,shift_eq];ring
  rw [sample,show (j+1)*shift n = 2^n*(2*j+1)+m by omega]
  exact moment h (by omega) _

public lemma sample_base (n : ℕ) (U : PS) (t : ℕ) :
    sample n U 0 t = cf 0 (radical⁻¹ * radical^t)*constantCoeff U := by
  have h : constantCoeff speed = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,speed_coeff,Symbol.slope]
  rw [sample,zero_mul,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
    map_mul,map_mul,map_mul,map_pow,map_pow,cascade_zero_coeff,h,radical_zero,one_pow,
    one_mul,mul_one,mul_one,← coeff_zero_eq_constantCoeff_apply (radical⁻¹),coeff_inv,
    ite_eq_left rfl,radical_zero,inv_one,one_mul]
end Lacunary
end
end MandelbrotArea.Faber
