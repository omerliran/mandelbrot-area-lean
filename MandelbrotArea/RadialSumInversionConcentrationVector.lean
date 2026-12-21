module

public import MandelbrotArea.RadialSumInversionConcentrationTest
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
# A weighted Cauchy estimate for all polynomials of bounded degree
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

@[expose] public def trace (n : ℕ) (a : ℕ → ℝ) :=
  ∑ k ∈ Finset.range (n+1), ((k:ℝ)+1)*a k

public lemma longer (d : P₁.natDegree ≤ n) :
    (∑ k ∈ Finset.range (n+1), ‖P₁.coeff k‖^2/(k+1)) = total P₁ := by
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ d))
  intro i _ b
  have g : P₁.natDegree < i := by simp only [Finset.mem_range] at b;omega
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt g]

public lemma cauchy (d : P₁.natDegree ≤ n) (v : ℕ → ℂ) :
    ‖∑ k ∈ Finset.range (n+1), P₁.coeff k * v k‖^2 ≤
      total P₁ * trace n (fun k ↦ ‖v k‖^2) := by
  let u := Finset.range (n+1)
  let f (k : ℕ) := ‖P₁.coeff k‖ / Real.sqrt (k+1)
  let g (k : ℕ) := Real.sqrt ((k:ℝ)+1) * ‖v k‖
  have a (k : ℕ) : f k * g k = ‖P₁.coeff k * v k‖ := by
    rw [norm_mul]
    unfold f g
    field_simp
  have b (k : ℕ) : f k ^ 2 = ‖P₁.coeff k‖^2/(k+1) := by
    unfold f
    rw [div_pow,Real.sq_sqrt (by positivity)]
  have e (k : ℕ) : g k ^ 2 = ((k:ℝ)+1)*‖v k‖^2 := by
    unfold g
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have t := Finset.sum_mul_sq_le_sq_mul_sq u f g
  simp only [u,a,b,e,longer d] at t
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans t

public lemma trace_sum {ι : Type} (n : ℕ) (S : Finset ι) (f : ℕ → ι → ℝ) :
    (∑ x ∈ S, trace n (fun k ↦ f k x)) = trace n (fun k ↦ ∑ x ∈ S, f k x) := by
  simp only [trace,Finset.mul_sum]
  rw [Finset.sum_comm]
end Concentration
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
