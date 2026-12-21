module

public import MandelbrotArea.RadialSumInversionConcentrationCompare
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

/-!
# Uniform relative lower bound independent of the coefficients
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

public lemma unit_volume : volume.real (ball (0:ℂ) 1) = π := by
  rw [measureReal_def,Complex.volume_ball,ENNReal.ofReal_one,one_pow,one_mul,
    ENNReal.coe_nnreal_eq,ENNReal.toReal_ofReal NNReal.pi.coe_nonneg]
  rfl

public lemma disk_mass (P : Polynomial ℂ) :
    (mass (value P)).toReal = ∫ z in ball (0:ℂ) 1, ‖value P z‖^2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ ↦ sq_nonneg _))
    (energy P ball_subset_closedBall).aestronglyMeasurable]
  rfl

public theorem relative (h : 0 < t) (m : π*t ≤ volume.real S)
    (s : S ⊆ closedBall (0:ℂ) 1) (b : MeasurableSet S) (P : Polynomial ℂ) :
    t*ratio t ^ P.natDegree * (mass (value P)).toReal ≤
      ∫ z in S, ‖value P z‖^2 := by
  let c := t*ratio t^P.natDegree
  let q := ∫ z in S, ‖value P z‖^2
  have y : IntegrableOn (fun _ : ℂ ↦ q) (ball (0:ℂ) 1) :=
    integrableOn_const measure_ball_lt_top.ne
  have u : (∫ z in ball (0:ℂ) 1, π*c * ‖value P z‖^2) ≤ ∫ _z in ball (0:ℂ) 1, q := by
    apply setIntegral_mono_on ((energy P ball_subset_closedBall).integrable.const_mul _) y
      measurableSet_ball
    intro z e
    apply le_trans _ (pointwise h m s b P (ball_subset_closedBall e))
    have a : 0 ≤ ratio t := by unfold ratio;positivity
    unfold c
    rw [← mul_assoc π, mul_assoc (π*t),mul_comm (ratio _ ^ _)]
    exact mul_le_mul_of_nonneg_right m (by positivity)
  rw [integral_const_mul,setIntegral_const,unit_volume,smul_eq_mul,mul_assoc,← disk_mass] at u
  exact (mul_le_mul_iff_right₀ Real.pi_pos).mp u
end Concentration
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
