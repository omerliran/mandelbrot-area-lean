module

public import MandelbrotArea.RadialSumInversionConcentrationLevel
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

/-!
# The mean loss contributed by each root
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

public lemma expense (a : ℂ) (h : 0 < t) :
    (∫⁻ z, ENNReal.ofReal (loss t a z)) ≤ ENNReal.ofReal (π*t) := by
  rw [lintegral_eq_lintegral_meas_lt volume
    (Eventually.of_forall (loss_nn t a)) (measurable_loss t a).aemeasurable]
  apply le_trans (setLIntegral_mono' measurableSet_Ioi (fun x e ↦ distribution a h e))
  have p : IntegrableOn (fun x ↦ π*t*Real.exp (-x)) (Ioi (0:ℝ)) :=
    (integrableOn_exp_neg_Ioi 0).integrable.const_mul (π*t)
  rw [← ofReal_integral_eq_lintegral_ofReal p.integrable
    (Eventually.of_forall (fun x ↦ by dsimp;positivity)),
    integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

public lemma loss_integrable (a : ℂ) (h : 0 < t) : Integrable (loss t a) := by
  refine ⟨(measurable_loss t a).aestronglyMeasurable,?_⟩
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (loss_nn t a))).mpr
    ((expense a h).trans_lt ENNReal.ofReal_lt_top)

public theorem loss_bound (S : Set ℂ) (a : ℂ) (h : 0 < t) :
    (∫ z in S, loss t a z) ≤ π*t := by
  have p := loss_integrable a h
  have q : 0 ≤ᵐ[volume] loss t a := Eventually.of_forall (loss_nn t a)
  apply (integral_mono_measure Measure.restrict_le_self q p).trans
  rw [integral_eq_lintegral_of_nonneg_ae q p.aestronglyMeasurable]
  exact (ENNReal.toReal_le_toReal
    (expense a h |>.trans_lt ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).mpr
      (expense a h) |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
end Concentration
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
