module

public import MandelbrotArea.RadialSumInversionConcentrationImage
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
# Pulling finite combinations through the Taylor coefficients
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

public lemma linear (S : Finset ℕ) (c : ℕ → ℂ) (f : ℕ → ℂ → ℂ)
    (p : ∀ k, AnalyticAt ℂ (f k) 0) (j : ℕ) :
    coeff (fun z ↦ ∑ k ∈ S, c k * f k z) j =
      ∑ k ∈ S, c k * coeff (f k) j := by
  have y (k : ℕ) (_ : k ∈ S) : ContDiffAt ℂ j (fun z ↦ c k * f k z) 0 :=
    (analyticAt_const.mul (p k)).contDiffAt
  unfold coeff
  rw [iteratedDeriv_fun_sum y,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [iteratedDeriv_const_mul_field,mul_div_assoc]

public lemma decompose (P : Polynomial ℂ) :
    value P = fun z ↦ ∑ k ∈ Finset.range (P.natDegree+1), P.coeff k * testPower k z :=
  funext fun _ ↦ Polynomial.eval_eq_sum_range _

public lemma coefficient (P : Polynomial ℂ) (j : ℕ) :
    coeff (value P) j = P.coeff j := by
  rw [decompose,linear _ _ _ (fun k ↦ power_analytic k _ (by simp))]
  simp only [power_coeff,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_range]
  split
  · rfl
  rename_i e
  exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

public lemma transform_coeff (P : Polynomial ℂ) (p : AnalyticOnNhd ℂ u (ball 0 1))
    (q : MapsTo u (ball 0 1) (closedBall 0 1)) (j : ℕ) :
    coeff (pull u (value P)) j =
      ∑ k ∈ Finset.range (P.natDegree+1), P.coeff k * coeff (pull u (testPower k)) j := by
  rw [← linear _ _ _ (fun k ↦ test_analytic (power_analytic k) p q 0 (mem_ball_self one_pos))]
  congr 1
  funext z
  simp only [pull,decompose,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
end Concentration
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
