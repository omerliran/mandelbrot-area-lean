module

public import MandelbrotArea.RadialSumInversionConcentrationArray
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A one-sided finite certificate for exceptional area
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



variable {φ : ℂ → ℝ≥0∞} {G : ι → ℂ → ℂ}
namespace Moments
variable {l : ℕ} {w₀ : ℝ}
namespace Inversion
open Passage
variable {E Y₀ : Set ℂ} {u v₁ : ℂ → ℂ} {J P₀ : ℝ}

namespace Concentration
variable {P₁ : Polynomial ℂ} {Z₁ : Set ℂ}

public theorem quantitative (P : Polynomial ℂ) (J : Finset Index) (h : 0 < t)
    (e : π*t ≤ volume.real (flip '' exceptional)) :
    t*ratio t^P.natDegree*total P ≤ gap P J := by
  have w := relative h e (within residual) (measurable residual) P
  rw [← image_mass residual,norm_eq,mul_left_comm] at w
  exact (mul_le_mul_iff_right₀ Real.pi_pos).mp (w.trans (shortfall P J))

public theorem monic (P : Polynomial ℂ) (J : Finset Index) (h : 0 < t)
    (e : π*t ≤ volume.real (flip '' exceptional)) :
    t*(t*Real.exp (-1))^P.natDegree*‖P.leadingCoeff‖^2 ≤ gap P J := by
  have w := leading h e (within residual) (measurable residual) P
  rw [← image_mass residual] at w
  have y := (mul_le_mul_of_nonneg_right e
    (show 0 ≤ ‖P.leadingCoeff‖^2 * (t*Real.exp (-1))^P.natDegree by positivity)).trans
    (w.trans (shortfall P J))
  apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
  exact le_trans (by apply le_of_eq;ring) y

public lemma elementary (h : 0 < t) (q : t ≤ 1) : t/27 ≤ ratio t := by
  have p : (2+Real.sqrt t)^2 ≤ 9 := by
    have a := Real.sqrt_le_one.mpr q
    nlinarith [Real.sqrt_nonneg t]
  have b : 1/3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (Real.exp_pos _) Real.exp_one_lt_three.le
  rw [ratio,show t/27=t/9*(1/3) by ring]
  gcongr

public theorem certificate (P : Polynomial ℂ) (J : Finset Index) (h : 0 < t)
    (q : t ≤ 1) (a : gap P J < t*(t/27)^P.natDegree*total P) :
    volume.real exceptional < 1296*π*t := by
  by_contra! y
  have e := quantitative P J h
    (le_trans (by linarith only [y]) (size residual))
  refine a.not_ge (le_trans ?_ e)
  have d := total_nn P
  gcongr
  exact elementary h q
end Concentration
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
