module

public import MandelbrotArea.TraceFieldTransfer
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

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# An error estimate on the inverse image of a slope disk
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

@[expose] public def predicted (μ : Space) (V : Family) (p : P) :=
  1+2*p.2*Form.slope μ V p

@[expose] public def defect (μ : Space) (V : Family) (p : P) :=
  ENNReal.ofReal (‖Form.slope μ V (next p)-predicted μ V p‖^2)

public lemma predicted_borel (μ : Space) (V : Family) :
    Measurable (predicted μ V) :=
  measurable_const.add ((measurable_const.mul measurable_snd).mul (Form.slope_borel _ _))

public lemma defect_borel (μ : Space) (V : Family) :
    Measurable (defect μ V) :=
  (((Form.slope_borel μ V).comp regular_next.continuous.measurable).sub
    (predicted_borel μ V)).norm.pow_const 2 |>.ennreal_ofReal

public lemma vertical (H : System μ V) (b : MeasurableSet K) (a : K ⊆ patch) :
    vert V (next ⁻¹' K) ≤ vert V K := by
  simpa using transfer H (0,1) b a

public theorem cell (H : System μ V) (b : MeasurableSet K) (a : K ⊆ patch)
    (d : ∀ p ∈ K, ‖Form.slope μ V p - w‖ ≤ ε) :
    (∫⁻ p in next ⁻¹' K, defect μ V p ∂vert V) ≤
      (4 * ENNReal.ofReal (ε^2)) * vert V K := by
  let F (p : P) := ENNReal.ofReal (‖w-predicted μ V p‖^2)
  have D : Measurable F := ((measurable_const.sub (predicted_borel μ V)).norm.pow_const _).ennreal_ofReal
  have Q : (∫⁻ p in next ⁻¹' K, F p ∂vert V) ≤ ENNReal.ofReal (ε^2) * vert V K := by
    have T := transfer H (1,w) b a
    simp only [one_mul] at T
    refine T.trans ?_
    rw [← setLIntegral_const]
    apply setLIntegral_mono' b
    intro p x
    rw [norm_sub_rev]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (d p x) 2)
  have A (p : P) (x : p ∈ next ⁻¹' K) :
      defect μ V p ≤ 2 * F p + 2 * ENNReal.ofReal (ε^2) := by
    have Y := (norm_sub_le_norm_sub_add_norm_sub (Form.slope μ V (next p)) w
      (predicted μ V p)).trans (add_le_add (d _ x) le_rfl)
    unfold defect F
    rw [← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    apply le_trans _ ENNReal.ofReal_add_le
    apply ENNReal.ofReal_le_ofReal
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) Y 2,sq_nonneg (ε-‖w-predicted μ V p‖)]
  refine (setLIntegral_mono' (b.preimage regular_next.continuous.measurable) A).trans ?_
  rw [lintegral_add_left (show Measurable (fun p ↦ 2 * F p) from measurable_const.mul D),lintegral_const_mul _ D,setLIntegral_const]
  apply le_trans (add_le_add (mul_le_mul_right Q _) (mul_le_mul_right (vertical H b a) _))
  exact le_of_eq (by ring)
end Field
end Tube

end
end MandelbrotArea.Periods.Backward
