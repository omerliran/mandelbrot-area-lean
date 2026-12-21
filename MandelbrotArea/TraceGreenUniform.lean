module

public import MandelbrotArea.TraceGreenTest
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
# Uniform geometric approximation of the escape rate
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

variable {φ ψ : P → ℝ} {e a p : P}

public lemma large_profile (v : ‖c‖ ≤ 4) (u : 8 ≤ ‖y‖) :
    |profile (‖y‖^2) - green c y| ≤ max (-Real.log (1/16)) (Real.log 4) := by
  have A := far v (show ‖(0:ℂ)‖ ≤ 4 by norm_num) u 0
  have d : 0 < ‖y‖ := by linarith
  have w : ¬‖y‖^2 ≤ 1 := by nlinarith
  rw [profile,ite_eq_right w,Real.log_pow,green,sub_neg_eq_add]
  change |Real.log (max (radius 0) (dist (0:ℂ) y) * Julia.value c y)| ≤ _ at A
  rw [dist_zero_left,max_eq_right ((unit 0).trans (by linarith)),
    Real.log_mul d.ne' (Julia.value_pos ..).ne'] at A
  rw [show ((2:ℕ):ℝ) * Real.log ‖y‖ / 2 = Real.log ‖y‖ by push_cast;ring]
  exact A

public lemma uniform_profile : ∃ C : ℝ, 0 ≤ C ∧ ∀ c y : ℂ, ‖c‖ ≤ 4 →
    |profile (‖y‖^2) - green c y| ≤ C := by
  have V : Continuous (fun p : P ↦ profile (‖p.2‖^2) - green p.1 p.2) :=
    (smooth.continuous.comp (continuous_snd.norm.pow 2)).sub continuous_green
  obtain ⟨B,K⟩ := ((isCompact_closedBall (0:ℂ) 4).prod
    (isCompact_closedBall (0:ℂ) 8)).exists_bound_of_continuousOn V.continuousOn
  refine ⟨max (max B 0) (max (-Real.log (1/16)) (Real.log 4)),le_max_of_le_left
    (le_max_right _ _),?_⟩
  intro c y v
  rcases le_total ‖y‖ 8 with p|p
  · exact le_max_of_le_left (le_max_of_le_left (K (c,y) ⟨mem_closedBall_zero_iff.mpr v,
      mem_closedBall_zero_iff.mpr p⟩))
  exact le_max_of_le_right (large_profile v p)

public theorem uniform : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ p ∈ box,
    |approxGreen n p - green p.1 p.2| ≤ ((2:ℝ)^n)⁻¹ * C := by
  obtain ⟨C,b,t⟩ := uniform_profile
  refine ⟨C,b,?_⟩
  intro n p v
  have H := t p.1 (poly n p) (mem_closedBall_zero_iff.mp v.1)
  have V : green p.1 p.2 = ((2:ℝ)^n)⁻¹ * green p.1 (poly n p) := by
    rw [poly,iterate_green,inv_mul_cancel_left₀ (by positivity)]
  rw [approxGreen,radial,V,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < ((2:ℝ)^n)⁻¹)]
  exact mul_le_mul_of_nonneg_left H (by positivity)
end Green
end Tube

end
end MandelbrotArea.Periods.Backward
