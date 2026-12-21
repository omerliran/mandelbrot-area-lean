module

public import MandelbrotArea.TraceWeakClipped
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

/-!
# Vanishing of the unscaled exterior logarithmic error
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
namespace Weak
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {μ : Space}

public theorem graph_null (H : Limit μ) (v : Continuous f) :
    (μ : Measure (ℂ × ℂ)) {x | x ∈ zone ∧ x.2 = f x.1} = 0 := by
  apply nonpos_iff_eq_zero.mp
  refine ge_of_tendsto tail_zero ?_
  filter_upwards [eventually_gt_atTop 0] with h y
  refine (measure_mono (t:=near outside f (radius h)) ?_).trans ((estimate H v y).trans ?_)
  · rintro x ⟨p,q⟩
    exact ⟨p,by rw [q,dist_self];exact positive _⟩
  refine le_trans ?_ (ENNReal.le_tsum (f:=fun j ↦ bill (j+h)) 0)
  rw [zero_add,bill]
  apply le_mul_of_one_le_left'
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ (by norm_num)))

@[expose] public def error (n : ℕ) (x : ℂ × ℂ) : ℝ :=
  Real.log (gap (critical n) x) - 2^n * green x.1 x.1

@[expose] public def exterior (μ : Space) (n : ℕ) :=
  ∫⁻ x in zone, ENNReal.ofReal |error n x| ∂(μ : Measure (ℂ × ℂ))

public theorem separate (H : Limit μ) (y : 0 < h) (n : ℕ) :
    exterior μ n ≤
      (∫⁻ x in zone, ENNReal.ofReal |capped h n x| ∂(μ : Measure (ℂ × ℂ))) + remainder h := by
  refine le_trans ?_ (add_le_add le_rfl (truncate H (critical_continuous n) y))
  rw [← lintegral_add_left (show Measurable (fun x ↦ ENNReal.ofReal |capped h n x|) from
    (continuous_capped h n).abs.measurable.ennreal_ofReal)]
  apply lintegral_mono
  intro x
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  rw [error,clipped_identity]
  exact (abs_sub_le _ (Real.log (max (radius h) (gap (critical n) x))) _).trans_eq
    (add_comm _ _)

/-- There is no surviving exterior contribution on the scale of a
single logarithm. No division by the degree on the left is necessary. -/
public theorem exterior_zero (H : Limit μ) :
    Tendsto (exterior μ) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε u
  have v := ENNReal.half_pos u.ne'
  obtain ⟨h,y,b⟩ := ((eventually_gt_atTop 0).and
    (ENNReal.tendsto_nhds_zero.mp tail_zero _ v)).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (clipped_integral H h) _ v] with n e
  exact (separate H y n).trans ((add_le_add e b).trans_eq (ENNReal.add_halves _))

public theorem exterior_witness :
    ∃ μ : Space, Limit μ ∧ Tendsto (exterior μ) atTop (𝓝 0) := by
  obtain ⟨μ,H⟩ := exists_limit
  exact ⟨μ,H,exterior_zero H⟩
end Weak
end Tube

end
end MandelbrotArea.Periods.Backward
