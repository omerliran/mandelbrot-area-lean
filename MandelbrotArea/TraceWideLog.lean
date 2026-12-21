module

public import MandelbrotArea.TraceWideBorel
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

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Uniform logarithmic tails above every parameter in the disk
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
namespace Wide
open Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ}

open Weak
variable {μ : Space}

@[expose] public def domain : Set (ℂ × ℂ) := {p | p.1 ∈ ball (0:ℂ) 3}

public lemma domain_open : IsOpen domain := isOpen_ball.preimage continuous_fst

public theorem graph_null (H : Limit μ) (v : Measurable f) :
    (μ : Measure (ℂ × ℂ)) {x | x ∈ domain ∧ x.2 = f x.1} = 0 := by
  apply nonpos_iff_eq_zero.mp
  refine ge_of_tendsto tail_zero ?_
  filter_upwards [all_targets] with h A
  refine (measure_mono (t:=near (ball 0 3) f (radius h)) ?_).trans ((A H v).trans ?_)
  · rintro x ⟨p,q⟩
    exact ⟨p,by rw [q,dist_self];exact positive _⟩
  refine le_trans ?_ (ENNReal.le_tsum (f:=fun j ↦ bill (j+h)) 0)
  rw [zero_add,bill]
  apply le_mul_of_one_le_left'
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ (by norm_num)))

@[expose] public def fee (f : ℂ → ℂ) (j : ℕ) :=
  (near (ball 0 3) f (radius j)).indicator
    (fun _ ↦ ENNReal.ofReal (8192*(2:ℝ)^j))

public theorem fees : ∀ᶠ h : ℕ in atTop, ∀ {μ : Space}, Limit μ →
    ∀ {f : ℂ → ℂ}, Measurable f →
    (∫⁻ x, ∑' k : ℕ, fee f (k+h) x ∂(μ : Measure (ℂ × ℂ))) ≤ remainder h := by
  obtain ⟨a,D⟩ := eventually_atTop.mp all_targets
  filter_upwards [eventually_ge_atTop a] with h v
  intro μ H f y
  have B (j : ℕ) := near_borel measurableSet_ball y (radius j) (S:=ball 0 3)
  have G (k : ℕ) : Measurable (fee f (k+h)) := measurable_const.indicator (B _)
  rw [lintegral_tsum (f:=fun k ↦ fee f (k+h)) (fun k ↦ (G k).aemeasurable)]
  apply ENNReal.tsum_le_tsum
  intro k
  rw [fee,lintegral_indicator_const (B _),bill]
  exact mul_le_mul_right (D (k+h) (by omega) H y) _

public theorem truncate : ∀ᶠ h : ℕ in atTop, ∀ {μ : Space}, Limit μ →
    ∀ {f : ℂ → ℂ}, Measurable f →
    (∫⁻ x in domain, ENNReal.ofReal |Real.log (gap f x) -
      Real.log (max (radius h) (gap f x))| ∂(μ : Measure (ℂ × ℂ))) ≤ remainder h := by
  filter_upwards [fees] with h A
  intro μ H f v
  refine le_trans ?_ (A H v)
  rw [← lintegral_indicator domain_open.measurableSet]
  apply lintegral_mono
  intro x
  by_cases p : x ∈ domain
  · rw [indicator_of_mem p]
    rcases lt_or_ge (gap f x) (radius h) with q|q
    · obtain ⟨j,l,X,Y⟩ := charge_level dist_nonneg q
      refine le_trans ?_ (ENNReal.le_tsum (f:=fun k ↦ fee f (k+h) x) (j-h))
      rw [Nat.sub_add_cancel l,fee,indicator_of_mem (show x ∈ near (ball 0 3) f (radius j)
        from ⟨p,X⟩)]
      exact ENNReal.ofReal_le_ofReal Y
    simp [max_eq_right q]
  rw [indicator_of_notMem p]
  exact bot_le
end Wide
end Tube

end
end MandelbrotArea.Periods.Backward
