module

public import MandelbrotArea.RadialSumInversionConcentrationVector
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
# One trace controls all additional rows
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

@[expose] public def basis (k : ℕ) := (Polynomial.X : Polynomial ℂ)^k

public lemma column (k : ℕ) (x : Index) :
    contribution (basis k) x = ‖matrix k x‖^2 / (order x + 1) := by
  simp [basis,contribution,Polynomial.coeff_X_pow,ite_mul]

public lemma row (d : P₁.natDegree ≤ n) (x : Index) :
    contribution P₁ x ≤ total P₁ * trace n (fun k ↦ contribution (basis k) x) := by
  have e : (∑ k ∈ Finset.range (P₁.natDegree+1), P₁.coeff k * matrix k x) =
      ∑ k ∈ Finset.range (n+1), P₁.coeff k * matrix k x := by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ d))
    intro i _ b
    have g : P₁.natDegree < i := by simp only [Finset.mem_range] at b;omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt g,zero_mul]
  rw [contribution,e]
  simp only [column,trace,← mul_div_assoc,← Finset.sum_div]
  exact div_le_div_of_nonneg_right (cauchy d (fun k ↦ matrix k x)) (by positivity)

public theorem increments (d : P₁.natDegree ≤ n) {I J : Finset Index} (a : I ⊆ J) :
    gap P₁ I - gap P₁ J ≤ total P₁ *
      trace n (fun k ↦ gap (basis k) I - gap (basis k) J) := by
  have r := Finset.sum_le_sum (s:=J \ I) (fun x _ ↦ row d x)
  rw [← Finset.mul_sum,trace_sum n _ (fun k ↦ contribution (basis k))] at r
  simp only [gap,sub_sub_sub_cancel_left,← Finset.sum_sdiff_eq_sub a]
  exact r
end Concentration
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
