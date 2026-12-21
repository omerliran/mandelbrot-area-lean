module

public import MandelbrotArea.TraceWeakBox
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

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Continuous densities for finite trace measures on a common compact set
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

/-- Using a continuous cap makes the corresponding scalar potential
twice continuously differentiable at the unit circle. -/
@[expose] public def weight (w : ℂ) := max 0 (1-‖w‖^2)

@[expose] public def density (n : ℕ) (x : ℂ × ℂ) : ℝ :=
  ((2:ℝ)^n)⁻¹ * weight ((quad x.1)^[n] x.2) *
    (‖response x.1 x.2 n‖^2 + ‖mulAt x.1 x.2 n‖^2)

public lemma nonnegative (n : ℕ) (x : ℂ × ℂ) : 0 ≤ density n x := by
  unfold density weight
  positivity

public lemma continuous_density (n : ℕ) : Continuous (density n) :=
  (continuous_const.mul (continuous_const.max
    (continuous_const.sub ((joint n).norm.pow 2)))).mul
    (((horizontal n).norm.pow 2).add ((vertical n).norm.pow 2))

public lemma compare (n : ℕ) (x : ℂ × ℂ) :
    ENNReal.ofReal (density n x) ≤ field n x := by
  unfold field density weight
  unfold uncurry param phase diskMass jac
  by_cases p : ‖(quad x.1)^[n] x.2‖ ≤ 1
  · have W : max 0 (1-‖(quad x.1)^[n] x.2‖^2) ≤ 1 :=
      max_le zero_le_one (sub_le_self _ (sq_nonneg _))
    have A := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left W
      (by positivity : 0 ≤ ((2:ℝ)^n)⁻¹)) (show 0 ≤ ‖response x.1 x.2 n‖^2 +
        ‖mulAt x.1 x.2 n‖^2 by positivity)
    refine (ENNReal.ofReal_le_ofReal A).trans_eq ?_
    rw [mul_one,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    simp [p]
  have v : 1-‖(quad x.1)^[n] x.2‖^2 ≤ 0 := sub_nonpos.mpr (one_le_pow₀ (not_le.mp p).le)
  simp [max_eq_left v]

@[expose] public def approx (n : ℕ) : Measure (ℂ × ℂ) :=
  ((volume.prod volume).withDensity (fun x ↦ ENNReal.ofReal (density n x))).restrict box

public lemma domination (n : ℕ) : approx n ≤ mass n := by
  refine Measure.le_iff.mpr ?_
  intro S b
  refine le_trans (Measure.restrict_le_self S) ?_
  rw [withDensity_apply _ b,mass,withDensity_apply _ b]
  exact lintegral_mono (compare n)

public lemma approx_bound (n : ℕ) :
    approx n univ ≤ 32 * (NNReal.pi:ℝ≥0∞)^2 := by
  have E : approx n univ = approx n box := by simp [approx,Measure.restrict_apply' compact_box.measurableSet]
  exact E.le.trans ((domination n box).trans (box_bound n))

public lemma beyond (n : ℕ) : approx n boxᶜ = 0 := by
  simp [approx,Measure.restrict_apply' compact_box.measurableSet]
end Weak
end Tube

end
end MandelbrotArea.Periods.Backward
