module

public import MandelbrotArea.TraceLiftMask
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

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Distributional testing above the entire closed parameter set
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
namespace Lift
open Compare
open Faber.Harmonic (angles)
open Weak Green Directional Fiber
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

variable {φ ψ : P → ℝ} {p : P} {χ : ℂ → ℝ}
variable {ν : Measure P}

@[expose] public def over : Set P := M ×ˢ univ
public lemma measurable_over : MeasurableSet over := M_measurable.prod MeasurableSet.univ

public lemma mask_limit (d : ContDiff ℝ 2 χ) (b : ∀ c, χ c ∈ Icc 0 1)
    (t : ∀ c, Tendsto (fun n : ℕ ↦ χ c ^ n) atTop
      (𝓝 (M.indicator (fun _ ↦ (1:ℝ)) c))) (I : Integrable φ ν) :
    Tendsto (fun n : ℕ ↦ ∫ p, χ p.1 ^ n * φ p ∂ν) atTop (𝓝 (∫ p in over, φ p ∂ν)) := by
  rw [← integral_indicator measurable_over]
  refine tendsto_integral_of_dominated_convergence (fun p ↦ ‖φ p‖)
    (fun n ↦ ((d.continuous.comp continuous_fst).pow n).aestronglyMeasurable.mul
      I.aestronglyMeasurable) I.norm ?_ ?_
  · intro n
    refine Eventually.of_forall fun p ↦ ?_
    have u := b p.1
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg u.1 _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ u.1 u.2)
  refine Eventually.of_forall fun p ↦ ?_
  have U := (t p.1).mul_const (φ p)
  by_cases h : p.1 ∈ M
  · simpa [over,indicator,h] using U
  simpa [over,indicator,h] using U

public theorem restriction (H : System μ V) (g : ContDiff ℝ 2 φ) (K : tsupport φ ⊆ box) :
    (∫ p in over, green p.1 p.2 * pair fiber φ p) =
      8 * ∫ p in over, φ p ∂vert V := by
  obtain ⟨χ,d,b,t⟩ := mask
  have U := mask_limit d b t
    (Green.integrable_mul (φ:=fun p ↦ green p.1 p.2) continuous_green
      (continuous_pair g fiber) (compact_pair (Green.compact K) _))
  have Y := (mask_limit d b t (ν:=vert V)
    (g.continuous.integrable_of_hasCompactSupport (Green.compact K))).const_mul 8
  refine tendsto_nhds_unique U (Y.congr fun n ↦ ?_)
  have A := (H.repr _ unit_fiber).test (fun p ↦ χ p.1 ^ n * φ p)
    (((d.comp contDiff_fst).pow n).mul g) (tsupport_mul_subset_right.trans K)
  rw [← A]
  apply integral_congr_ae
  refine Eventually.of_forall fun p ↦ ?_
  dsimp only
  rw [weighted g (d.pow n)]
  ring
end Lift
end Tube

end
end MandelbrotArea.Periods.Backward
