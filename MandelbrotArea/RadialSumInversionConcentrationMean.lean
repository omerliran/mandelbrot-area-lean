module

public import MandelbrotArea.RadialSumInversionConcentrationRoots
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
# Integrating the product estimate at its logarithmic mean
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

public lemma tangent (n : ℕ) (x : ℝ) :
    Real.exp (-1)^n * ((n+1:ℝ)-x) ≤ Real.exp (-x) := by
  calc
    _ ≤ Real.exp (-1)^n * Real.exp (n-x) := by
      exact mul_le_mul_of_nonneg_left
        (by linarith only [Real.add_one_le_exp (n-x)]) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add];congr 1;ring

public theorem mean (h : 0 < t) (m : π*t ≤ volume.real S) (s : volume S ≠ ⊤)
    (l : List ℂ) {u : ℝ} (p : 0 ≤ u) {G₀ : ℂ → ℝ}
    (H : IntegrableOn G₀ S)
    (e : ∀ᵐ z ∂volume.restrict S, u * Real.exp (-cost t l z) ≤ G₀ z) :
    volume.real S*(u*Real.exp (-1)^l.length) ≤ ∫ z in S, G₀ z := by
  obtain ⟨q,b⟩ := cost_bound h S l
  let n : ℝ := l.length
  let r := u * Real.exp (-1)^l.length
  have i : IntegrableOn (fun _ ↦ n+1) S := integrableOn_const s
  have j := i.integrable.sub q.integrable
  have v : (∫ z in S, r*((n+1)-cost t l z)) ≤ ∫ z in S, G₀ z := by
    apply integral_mono_ae (j.const_mul r) H
    filter_upwards [e] with z y
    dsimp [r,n]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (tangent _ _) p).trans y
  apply le_trans _ v
  rw [integral_const_mul, integral_sub i q, setIntegral_const,smul_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have d := b.trans (mul_le_mul_of_nonneg_left m (Nat.cast_nonneg _))
  unfold n
  linarith only [d]
end Concentration
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
