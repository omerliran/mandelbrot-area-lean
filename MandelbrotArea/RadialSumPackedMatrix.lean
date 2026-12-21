module

public import MandelbrotArea.RadialSumPackedBinomial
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
# A triangular system with diagonal bounded by the fourth moment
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

namespace Average
variable {A₀ B₁ : ℝ} {i₀ : ι}

/-- Every entry of the transition matrix is a finite expression
in real zeta values and the contraction scale. -/
@[expose] public def matrix (s : ℝ) (i j : ℕ) (x : ℕ × ℕ) :=
  (scalar s i j (x.1+x.2) (i-x.1+(j-x.2)):ℂ)*binomial i j x

public lemma matrix_named (h : Named (s:ℂ)) (i j : ℕ) (x : ℕ × ℕ) :
    Named (matrix s i j x) := by
  rw [matrix,scalar,Complex.ofReal_mul,Complex.ofReal_pow]
  exact named_mul (named_mul (named_pow h _) (named_radial (by omega) h _ _))
    (named_mul (named_nat _) (named_nat _))

public lemma matrix_sum (s : ℝ) (i j : ℕ) (x : ℕ × ℕ) :
    HasSum (fun v : Turn ↦ (discount 4 v:ℂ)*block s i j x v) (matrix s i j x) := by
  refine ((scalar_sum s i j (x.1+x.2) (i-x.1+(j-x.2))).mul_right
    (binomial i j x)).congr_fun fun v ↦ ?_
  simp only [block,mul_assoc]

public theorem diagonal_bound (a : Scale s) (i j : ℕ) :
    ‖matrix s i j (i,j)‖ ≤ mass 4 := by
  have h (v : Turn) : ‖(discount 4 v:ℂ)*block s i j (i,j) v‖ ≤ discount 4 v := by
    simp only [block,basis,binomial,Nat.choose_self,Nat.sub_self,zero_add,pow_zero,
      Nat.cast_one,mul_one,norm_mul,norm_pow,Complex.norm_conj,unit_norm,one_pow,one_mul,
      Complex.norm_real,Real.norm_of_nonneg (nn _ _),Real.norm_of_nonneg (radius_pos a v).le]
    exact mul_le_of_le_one_right (nn _ _) (pow_le_one₀ (radius_pos a v).le
      (by linarith only [radius_small a v]))
  rw [← (matrix_sum s i j (i,j)).tsum_eq]
  exact (majorize (discount_sum (by decide : 3 ≤ 4)) h).2

public theorem triangular (a : Scale s) (i j : ℕ) :
    entry s i j - (origin i j:ℂ) =
      ∑ x ∈ box i j, matrix s i j x * entry s x.1 x.2 := by
  apply (entry_equation a i j).unique
  have H := hasSum_sum (s:=box i j)
    (fun x _ ↦ (matrix_sum s i j x).mul_right (entry s x.1 x.2))
  refine H.congr_fun fun v ↦ ?_
  rw [expand_average a,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
