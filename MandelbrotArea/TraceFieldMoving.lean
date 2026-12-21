module

public import MandelbrotArea.TraceFieldMultiply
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
# Full convergence with a smoothly varying field of directions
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
namespace Field
open Form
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

variable {φ ψ : P → ℝ} {G G' : ℕ → P → ℝ} {A₀ A₁ : P → ℝ} {d₀ : P → P}

/-- Smooth fields can be tested on the original sequence, even
when the limiting system was extracted along a filter. -/
public theorem moving (H : System μ V) (d : ContDiff ℝ 2 d₀) :
    Tested V (fun n p ↦ portion (d₀ p) n p) (cost μ V d₀) := by
  have U := fixed (e:=(1,0)) H unit_coord
  have W := fixed (e:=(0,1)) H unit_fiber
  have R := fixed (e:=(1,1)) H (by simp [Prod.norm_def])
  have J := fixed (e:=(1,Complex.I)) H (by simp [Prod.norm_def])
  have M : ContDiff ℝ 2 (fun p ↦ conj (d₀ p).1 * (d₀ p).2) :=
    (Complex.conjCLE.contDiff.comp d.fst).mul d.snd
  have A : ContDiff ℝ 2 (fun p ↦ (conj (d₀ p).1 * (d₀ p).2).re) :=
    Complex.reCLM.contDiff.comp M
  have B : ContDiff ℝ 2 (fun p ↦ (conj (d₀ p).1 * (d₀ p).2).im) :=
    Complex.imCLM.contDiff.comp M
  have T : Tested V (fun n p ↦ Form.quadratic (raw n p) (d₀ p))
      (fun p ↦ Form.quadratic (fun e ↦ ‖e.2-e.1*Form.slope μ V p‖^2) (d₀ p)) :=
    (((U.multiply (d.fst.norm_sq ℝ)).add (W.multiply (d.snd.norm_sq ℝ))).add
      (((R.sub U).sub W).multiply A)).add (((J.sub U).sub W).multiply B)
  simp_rw [← Form.identity_raw,← expand] at T
  exact T
end Field
end Tube

end
end MandelbrotArea.Periods.Backward
