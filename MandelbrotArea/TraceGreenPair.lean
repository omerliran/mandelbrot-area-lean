module

public import MandelbrotArea.TraceGreenDirection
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

/-!
# Cancellation of the holomorphic second derivatives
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
namespace Green
open Weak
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {F : P → ℂ} {φ ψ : P → ℝ} {e a p : P}

open Complex

@[expose] public def pair (e : P) (φ : P → ℝ) (p : P) :=
  second e φ p + second (I • e) φ p

public lemma cancel (z a b : ℂ) :
    expression z a b + expression z (I*a) (-b) =
      4 * Weak.weight z * ‖a‖^2 := by
  rw [← weight_eq]
  simp [expression,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

public theorem pair_radial (H : ContDiff ℂ 2 F) (e p : P) :
    pair e (radial F) p = 4 * Weak.weight (F p) * ‖fderiv ℂ F p e‖^2 := by
  have A : fderiv ℂ (fderiv ℂ F) p (I • e) (I • e) =
      -fderiv ℂ (fderiv ℂ F) p e e := by
    rw [map_smul,map_smul,smul_apply,smul_smul,I_mul_I,neg_one_smul]
  rw [pair,evaluate H,evaluate H,A,map_smul,smul_eq_mul,cancel]

@[expose] public def lap (φ : P → ℝ) (p : P) :=
  pair (1,0) φ p + pair (0,1) φ p

@[expose] public def poly (n : ℕ) (p : P) := (quad p.1)^[n] p.2

public lemma polynomial (n : ℕ) : ContDiff ℂ 2 (poly n) := by
  induction n with
  | zero => exact contDiff_snd
  | succ n ih =>
    unfold poly
    simp only [iterate_succ_apply',quad]
    exact (ih.pow 2).add contDiff_fst

public lemma left (n : ℕ) (p : P) :
    fderiv ℂ (poly n) p (1,0) = response p.1 p.2 n := by
  have D := ((polynomial n).differentiable (by decide) p).hasFDerivAt
  have E := D.comp_hasDerivAt (f:=fun z ↦ (z,p.2)) p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  exact E.deriv.symm

public lemma right (n : ℕ) (p : P) :
    fderiv ℂ (poly n) p (0,1) = mulAt p.1 p.2 n := by
  have D := ((polynomial n).differentiable (by decide) p).hasFDerivAt
  have E := D.comp_hasDerivAt (f:=fun z ↦ (p.1,z)) p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  exact E.deriv.symm.trans (state p.1 p.2 n).2.deriv
end Green
end Tube

end
end MandelbrotArea.Periods.Backward
