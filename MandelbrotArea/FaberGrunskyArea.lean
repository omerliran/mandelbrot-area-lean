module

public import MandelbrotArea.FaberGrunskyDefect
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
# The Mandelbrot area as the first entry of the inverse defect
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
namespace Grunsky
open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff
open Dynamical
variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}
open Mirror
variable {s₀ t₀ : ℕ → ℂ}

public lemma order_one (f : ℂ → ℂ) : front f 1 principal = f := by
  funext z
  simp [front,principal]

public lemma first_row (f : ℂ → ℂ) (j : ℕ) :
    matrix f 1 j = coeff f (1+j) := by rw [matrix,order_one]

public lemma first_column (a : AnalyticAt ℂ f 0) (v : f 0 = 1) (j : ℕ) :
    matrix f j 1 = (j:ℂ)*coeff f (1+j) := by
  simpa only [first_row,Nat.cast_one,one_mul] using (transpose a v one_pos j).symm

public theorem parameter_product (q : 0 < m) (l : m ≤ d) :
    HasSum (fun j : ℕ ↦ conj (matrix (pray 2) d j)*matrix (pray 2) j m)
      ((0:ℂ)^(d-m) - pairing M (poly (pray 2) d principal) (poly (pray 2) m principal)
        / ((π:ℂ)*m)) := by
  have e (z) (u : z ∈ punctured) : pray 2 z = z*param z := by
    have r : z ≠ 0 := u.2
    unfold param
    field_simp
  simpa only [parameter.2] using defect pray_analyticOnNhd pray_zero e parameter.1 q l

public theorem area :
    HasSum (fun j : ℕ ↦ conj (matrix (pray 2) 1 j)*matrix (pray 2) j 1)
      (1 - (volume.real M:ℂ)/π) := by
  have h := parameter_product one_pos le_rfl
  have c : poly (pray 2) 1 principal = id := by
    funext z; simp [poly,principal]
  rw [c,pair_self] at h
  simpa only [Nat.sub_self,pow_zero,Nat.cast_one,mul_one,density,deriv_id,norm_one,one_pow,
    setIntegral_const,smul_eq_mul] using h
end Grunsky
end
end MandelbrotArea.Faber
