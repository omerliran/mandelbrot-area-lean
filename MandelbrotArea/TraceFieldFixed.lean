module

public import MandelbrotArea.TraceFieldStages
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
# The limiting square for a fixed direction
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

public lemma factor_cost (μ : Space) (V : Family) (e : P) (p : P) :
    Form.normSquare μ V e p = ((cost μ V (fun _ ↦ e) p).toNNReal : ℝ≥0∞) := rfl

public lemma fixed (H : System μ V) (u : ‖e‖ ≤ 1) :
    Tested V (portion e) (cost μ V (fun _ ↦ e)) := by
  constructor
  · intro φ g K n
    exact Green.integrable_mul (continuous_portion _ _) g.continuous
      (Green.compact (K.trans inter_subset_left))
  · intro φ g K
    have A : IntegrableOn φ Wide.domain (V e u : Measure P) :=
      (g.continuous.integrable_of_hasCompactSupport
        (Green.compact (K.trans inter_subset_left))).integrableOn
    unfold IntegrableOn at A
    have d : Measurable (fun p ↦ (cost μ V (fun _ ↦ e) p).toNNReal) :=
      (measurable_const.sub (measurable_const.mul
        (Form.slope_borel μ V))).norm.pow_const 2 |>.real_toNNReal
    rw [change H u] at A
    have W := (integrable_withDensity_iff_integrable_smul d).mp A
    unfold IntegrableOn
    simpa only [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg _),smul_eq_mul,cost] using W
  intro φ g K
  have A := all_stages H u g (K.trans inter_subset_left)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Wide.domain)
    (fun p t ↦ image_eq_zero_of_notMem_tsupport (f:=φ) (fun y ↦ t (K y).2)),
    change H u,integral_withDensity_eq_integral_toReal_smul (Form.square_measurable ..)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at A
  simpa only [Form.normSquare,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,cost] using A
end Field
end Tube

end
end MandelbrotArea.Periods.Backward
