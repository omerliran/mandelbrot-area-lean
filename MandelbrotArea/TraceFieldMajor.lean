module

public import MandelbrotArea.TraceFieldForward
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
# A common upper bound for smooth minorants of a set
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

public lemma measurable_cost (μ : Space) (V : Family) (e : P) :
    Measurable (cost μ V (pull e)) :=
  ((regular_pull e).continuous.snd.measurable.sub
    ((regular_pull e).continuous.fst.measurable.mul
      (Form.slope_borel μ V))).norm.pow_const 2

public theorem upper (H : System μ V) (e : P) (g : ContDiff ℝ 2 φ)
    (k : tsupport φ ⊆ window) (b : MeasurableSet O) (a : O ⊆ window)
    (y : ∀ p, φ p ∈ Icc 0 1) (u : Function.support φ ⊆ O) :
    (∫⁻ p in next ⁻¹' O, ENNReal.ofReal (cost μ V (pull e) p * φ (next p)) ∂vert V)
      ≤ (result V e : Measure P) O := by
  have s : next ⁻¹' O ⊆ Wide.domain :=
    ((preimage_mono a).trans back).trans inter_subset_right
  have A : tsupport (φ ∘ next) ⊆ window :=
    ((tsupport_comp_subset_preimage _ regular_next.continuous).trans
      (preimage_mono k)).trans back
  have X := (moving H (regular_pull e)).limit (g.comp regular_next) A
  have Y := (moving H (d₀:=fun _ ↦ e) contDiff_const).limit g k
  refine le_trans (lintegral_mono_set s) ?_
  refine le_trans ?_ (le_trans (ENNReal.ofReal_le_ofReal (inequality H e g k
    (fun p ↦ (y p).1))) ?_)
  · exact (ofReal_integral_eq_lintegral_ofReal X (Eventually.of_forall fun p ↦
      mul_nonneg (sq_nonneg _) (y (next p)).1)).symm.le
  rw [ofReal_integral_eq_lintegral_ofReal Y (Eventually.of_forall fun p ↦
    mul_nonneg (sq_nonneg _) (y p).1),result_eq,Form.on_sets H e b
      (a.trans inter_subset_right),← lintegral_indicator b]
  refine le_trans (setLIntegral_le_lintegral _ _) (lintegral_mono ?_)
  intro p
  by_cases d : p ∈ O
  · rw [indicator_of_mem d]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (sq_nonneg _) (y p).2)
  have q : φ p = 0 := not_ne_iff.mp fun v ↦ d (u v)
  simp [q]
end Field
end Tube

end
end MandelbrotArea.Periods.Backward
