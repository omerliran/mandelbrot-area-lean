module

public import MandelbrotArea.RadialSumInversionConcentrationFinite
public import MandelbrotArea.RadialSumAnnulusAlgebraic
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
# Finite algebraic comparisons from the centers alone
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

open Lauricella (K)

public lemma center (i : Other) (k j : ℕ) :
    matrix k (.inr (i,j)) =
      -4 * solve (Jet.value (central i.val).val (period i.val-1)) (k+2) j := by
  have h : Jet.value (central i.val).val (period i.val-1) = coeff (extended i.val) := by
    have u : index (central i.val) = period i.val-1 := by rw [index,central_spec]
    funext n
    rw [← u,Jet.value_eq,LogDisk.coefficient_eq]
  rw [h,solve_eq]
  rfl

public theorem matrix_alg (k : ℕ) (i : Index) : matrix k i ∈ K := by
  cases i with
  | inl j =>
    change ((j:ℂ)+1)*(powers (k+1) (j+1):ℂ)/((k:ℂ)+1) ∈ K
    exact K.div_mem (K.mul_mem (K.add_mem (K.natCast_mem _) K.one_mem)
      (K.algebraMap_mem _)) (K.add_mem (K.natCast_mem _) K.one_mem)
  | inr x =>
    change -4*coeff (field x.1 (k+2)) x.2 ∈ K
    rw [← solve_eq]
    exact K.mul_mem (by simp) (solve_alg (coefficients_alg _) _ _)

public lemma square {z : ℂ} (e : z ∈ K) (j : ℕ) :
    IsAlgebraic ℚ (‖z‖^2 / (j+1:ℝ)) := by
  apply (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
  apply mem_algebraicClosure_iff.mp
  rw [map_div₀,map_add,map_natCast,map_one]
  exact K.div_mem (norm_square_alg e) (K.add_mem (K.natCast_mem _) K.one_mem)

public lemma add_alg {τ : Type} {f : τ → ℝ} {s : Finset τ}
    (h : ∀ i ∈ s, IsAlgebraic ℚ (f i)) : IsAlgebraic ℚ (∑ i ∈ s, f i) :=
  mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℝ).sum_mem
    fun i e ↦ mem_algebraicClosure_iff.mpr (h i e))

public theorem total_alg (u : ∀ i, P₁.coeff i ∈ K) : IsAlgebraic ℚ (total P₁) :=
  add_alg fun i _ ↦ square (u i) i

public theorem gap_alg (u : ∀ i, P₁.coeff i ∈ K) (J : Finset Index) :
    IsAlgebraic ℚ (gap P₁ J) := by
  unfold gap total contribution
  apply IsAlgebraic.sub
  · exact total_alg u
  apply add_alg
  intro x _
  exact square (K.sum_mem fun i _ ↦ K.mul_mem (u _) (matrix_alg i x)) _
end Concentration
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
