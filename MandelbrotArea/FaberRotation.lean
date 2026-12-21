module

public import MandelbrotArea.FaberPolar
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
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
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Rotation rule for real derivatives in the complex plane
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w a b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

public lemma rotation (A : ℂ →L[ℝ] ℂ) (z : ℂ) :
    A z + I * A (z*I) = conj z * (A 1 + I*A I) := by
  have E (w : ℂ) : A w = (w.re:ℂ)*A 1 + (w.im:ℂ)*A I := by
    have U := A.map_add (w.re • (1:ℂ)) (w.im • I)
    rw [map_smul,map_smul,Complex.real_smul,Complex.real_smul,
      mul_one,Complex.re_add_im,Complex.real_smul,Complex.real_smul] at U
    exact U
  rw [E z,E (z*I),Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_neg]
  have J : conj z = (z.re:ℂ)-(z.im:ℂ)*I := by
    simpa [sub_eq_add_neg] using (Complex.re_add_im (conj z)).symm
  rw [J]
  linear_combination (z.im:ℂ) * A I * Complex.I_mul_I

public lemma scaled_rotation (A : ℂ →L[ℝ] ℂ) (r : ℝ) (z : ℂ) (e : ‖z‖ = 1) :
    ((r:ℂ)*z)*A z + (I*z)*A (((r:ℂ)*z)*I) = (r:ℂ) * (A 1 + I*A I) := by
  have y : z*conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,e,one_pow,Complex.ofReal_one]
  rw [mul_assoc (r:ℂ) z I,← Complex.real_smul (z:=z*I),map_smul,Complex.real_smul]
  calc
    _ = (r:ℂ)*z*(A z + I*A (z*I)) := by ring
    _ = _ := by rw [rotation,mul_assoc (r:ℂ),← mul_assoc z,y,one_mul]
end
end MandelbrotArea.Faber
