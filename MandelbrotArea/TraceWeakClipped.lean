module

public import MandelbrotArea.TraceWeakBound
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
# Convergence of the capped errors in the exterior region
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

@[expose] public def capped (h n : ℕ) (x : ℂ × ℂ) : ℝ :=
  kernel h (x,critical n x.1)

public lemma continuous_capped (h n : ℕ) : Continuous (capped h n) :=
  (continuous_kernel h).comp
    (continuous_id.prodMk ((critical_continuous n).comp continuous_fst))

public lemma clipped_identity (h n : ℕ) (x : ℂ × ℂ) :
    capped h n x = Real.log (max (radius h) (gap (critical n) x)) -
      2^n * green x.1 x.1 := by
  rw [← diagonal]
  unfold capped kernel
  rw [Real.log_mul (lt_max_of_lt_left (positive h)).ne' (Julia.value_pos ..).ne',
    green,sub_neg_eq_add]
  rfl

public lemma clipped_limit (h : ℕ) {x : ℂ × ℂ} (u : x ∈ zone) :
    Tendsto (fun n ↦ capped h n x) atTop (𝓝 0) := by
  have K := (approach (Y:=fun n ↦ critical n x.1) (escape_large u.2) x.1 x.2 h).log one_ne_zero
  rw [Real.log_one] at K
  exact K

public lemma supported (H : Limit μ) : ∀ᵐ x ∂(μ : Measure (ℂ × ℂ)), x ∈ box :=
  mem_ae_iff.mpr H.support

public theorem clipped_integral (H : Limit μ) (h : ℕ) :
    Tendsto (fun n ↦ ∫⁻ x in zone, ENNReal.ofReal |capped h n x| ∂(μ : Measure (ℂ × ℂ)))
      atTop (𝓝 0) := by
  obtain ⟨C,B⟩ := uniform_kernel h
  have W : (∫⁻ _ in zone, (0:ℝ≥0∞) ∂(μ : Measure (ℂ × ℂ))) = 0 := lintegral_zero
  rw [← W]
  refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ ENNReal.ofReal C)
    (fun n ↦ (continuous_capped h n).abs.measurable.ennreal_ofReal) ?_ ?_ ?_
  · intro n
    filter_upwards [ae_restrict_of_ae (supported H)] with x p
    exact ENNReal.ofReal_le_ofReal (B x p (critical n x.1))
  · rw [setLIntegral_const]
    finiteness
  · filter_upwards [ae_restrict_mem zone_open.measurableSet] with x p
    simpa only [abs_zero,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (clipped_limit h p).abs
end Weak
end Tube

end
end MandelbrotArea.Periods.Backward
