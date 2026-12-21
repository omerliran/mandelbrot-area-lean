module

public import MandelbrotArea.TraceQuadraticSigned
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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.MeasureTheory.Measure.Portmanteau

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Recovering the quadratic form from four directions
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Form
open Slope
open Weak Green Directional Fiber Compare
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

variable {ε : ℝ} {e p a₁ a₂ a₃ a₄ : P} {I : Filter ℕ}

variable {ν : Measure P} {F : ℕ → Measure P} {J : Ultrafilter ℕ} {X Y : Set P}

@[expose] public def realPart (f : P → ℝ) :=
  f (1,1) - f (1,0) - f (0,1)

@[expose] public def imagPart (f : P → ℝ) :=
  f (1,Complex.I) - f (1,0) - f (0,1)

@[expose] public def quadratic (f : P → ℝ) (e : P) :=
  ‖e.1‖^2 * f (1,0) + ‖e.2‖^2 * f (0,1) +
    (conj e.1 * e.2).re * realPart f + (conj e.1 * e.2).im * imagPart f

public lemma combination (e : P) :
    linear (fun f ↦ f e - quadratic f e) :=
  linear_minus (linear_dir e)
    (linear_plus (linear_plus (linear_plus
      (linear_mul _ (linear_dir (1,0))) (linear_mul _ (linear_dir (0,1))))
      (linear_mul _ (linear_minus (linear_minus (linear_dir (1,1))
        (linear_dir (1,0))) (linear_dir (0,1)))))
      (linear_mul _ (linear_minus (linear_minus (linear_dir (1,Complex.I))
        (linear_dir (1,0))) (linear_dir (0,1)))))

public theorem identity_raw (n : ℕ) (p e : P) :
    raw n p e = quadratic (raw n p) e := by
  simp only [quadratic,realPart,imagPart,raw,portion_eq]
  rw [Directional.expand e]
  simp only [show ((1,1):P) = ((1,0):P)+(0,1) by ext <;> simp,
    show ((1,Complex.I):P) = ((1,0):P)+Complex.I • ((0,1):P) by ext <;> simp,
    map_add,map_smul,smul_eq_mul,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.I_re,Complex.I_im]
  ring

public theorem identity_density (H : System μ V) (e : P) :
    ∀ᵐ p ∂(μ : Measure P), qform μ V p e = quadratic (qform μ V p) e := by
  simpa only [sub_eq_zero] using lift_zero H (combination e)
    (fun n p ↦ sub_eq_zero.mpr (identity_raw n p e))
end Form
end Tube

end
end MandelbrotArea.Periods.Backward
