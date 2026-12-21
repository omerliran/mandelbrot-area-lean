module

public import MandelbrotArea.TraceSliceLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Ray.Multibrot.Potential
import Ray.Multibrot.Basic
import Ray.Dynamics.Potential
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod

import Ray.Dynamics.Postcritical
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Mathlib.Analysis.Calculus.Deriv.Pow

import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The explicit mass inside any circle in external coordinates
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Slice
open Weak
open Green (expression profile curvature slope_at curvature_at smooth)
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {F : ℂ → ℂ} {φ ψ : ℂ → ℝ} {e p : ℂ}

open Julia Parapuzzle Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

@[expose] public def step (s : ℝ) := 1 - (max 0 (1-s))^2
@[expose] public def mass (m : ℕ) (r : ℝ) := step ((2*r^m)^2)
@[expose] public def rate (m : ℕ) (r : ℝ) := r * kernel m r

public lemma differentiate (s : ℝ) : HasDerivAt step (2 * max 0 (1-s)) s := by
  have A (t : ℝ) : HasDerivAt (fun y : ℝ ↦ 1 - (1-y)^2) (2 * (1-t)) t := by
    convert ((((hasDerivAt_id' t).const_sub 1).fun_pow 2).const_sub 1) using 1
    norm_num
  have B := Green.join (p:=fun y : ℝ ↦ 1 - (1-y)^2) (q:=fun _ ↦ 1)
    (p':=fun y ↦ 2 * (1-y)) (q':=fun _ ↦ 0) A
    (fun t _ ↦ hasDerivAt_const t _) (by norm_num) (by norm_num) s
  convert B using 1
  · funext y
    unfold step
    split_ifs with h
    · rw [max_eq_right (sub_nonneg.mpr h)]
    simp [max_eq_left (sub_nonpos.mpr (not_le.mp h).le)]
  · split_ifs with h
    · rw [max_eq_right (sub_nonneg.mpr h)]
    simp [max_eq_left (sub_nonpos.mpr (not_le.mp h).le)]

public theorem primitive (hm : 0 < m) (r : ℝ) :
    HasDerivAt (mass m) (rate m r) r := by
  have H := (((hasDerivAt_id' r).fun_pow m).const_mul 2).fun_pow 2
  convert (differentiate _).comp r H using 1
  · rfl
  unfold rate kernel
  have u : (m:ℝ) ≠ 0 := by positivity
  have t : r^m = r^(m-1)*r := by rw [← pow_succ,Nat.sub_add_cancel hm]
  rw [t]
  push_cast
  field_simp
  ring

public lemma rate_cont (m : ℕ) : Continuous (rate m) := by
  unfold rate kernel
  fun_prop

public lemma rate_nonneg (m : ℕ) (v : 0 ≤ r) : 0 ≤ rate m r := by
  unfold rate kernel
  positivity
end Slice
end Tube

end
end MandelbrotArea.Periods.Backward
