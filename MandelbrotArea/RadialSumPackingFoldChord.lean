module

public import MandelbrotArea.RadialSumContactSmall
public import MandelbrotArea.RadialSumQuadraticRotation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Complex.Poisson
/-!
# The chord separating two distinct finite orders
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}


namespace Fold
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}
variable {e : Edge} {h g₀ : ℂ → ℂ}

public lemma principal_chord (h : ‖z‖ = 1) :
    2*‖Complex.log z‖ ≤ π*‖z-1‖ := by
  have C := Real.cos_le_one_sub_mul_cos_sq (Complex.abs_arg_le_pi z)
  have E := Complex.norm_mul_cos_arg z
  rw [h,one_mul] at E
  rw [E] at C
  have P := Real.pi_pos
  field_simp at C
  suffices (2*‖Complex.log z‖)^2 ≤ (π*‖z-1‖)^2 from
    le_of_sq_le_sq this (by positivity)
  rw [mul_pow,mul_pow,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub,Complex.normSq_one,map_one,mul_one,Complex.normSq_eq_norm_sq z,h]
  have L : Complex.normSq (Complex.log z) = z.arg^2 := by
    simp [Complex.normSq_apply,Complex.log_re,Complex.log_im,h,sq]
  rw [L]
  linarith only [C]

public theorem chord (h : v ≠ v') :
    4 ≤ (orderOf v.val:ℝ)*(orderOf v'.val:ℝ)*‖v.val-v'.val‖ := by
  have n : v'.val ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_norm];norm_num)
  have a : ‖v.val/v'.val‖ = 1 := by rw [norm_div,unit_norm,unit_norm,div_one]
  have r := rotation_distance (v:=v) (zero_lt_one.trans v'.property)
    (pow_orderOf_eq_one v'.val) (fun e ↦ h (Subtype.ext e.symm))
    (a:=Complex.log (v.val/v'.val)) (z:=0) (by
      rw [Complex.exp_log (norm_ne_zero_iff.mp (by rw [a];norm_num)),
        Complex.exp_zero,mul_one,mul_div_cancel₀ _ n])
  rw [sub_zero] at r
  have C := principal_chord a
  rw [div_sub_one n,norm_div,unit_norm,div_one] at C
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith only [r,mul_le_mul_of_nonneg_left C
    (show 0 ≤ (orderOf v.val:ℝ)*(orderOf v'.val:ℝ) by positivity)]

end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
