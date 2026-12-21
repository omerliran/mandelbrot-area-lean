module

public import MandelbrotArea.RadialSumAnnulusCenter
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

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.HasPrimitives
/-!
# Algebraicity of every row after removing pi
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

open Lauricella (K)

public lemma solve_alg {u : ℕ → ℂ} (a : ∀ i, u i ∈ K) (k j : ℕ) : solve u k j ∈ K := by
  induction k generalizing j with
  | zero =>
    exact K.mul_mem (K.add_mem (K.natCast_mem j) K.one_mem) (a _)
  | succ k ih =>
    apply quotient_alg _ ih
    intro n
    have t : (4:ℂ) ∈ K := by simp
    apply K.mul_mem t
    apply K.add_mem (a _)
    split
    · exact K.one_mem
    exact K.zero_mem

public lemma norm_square_alg (h : z ∈ K) : (↑(‖z‖^2:ℝ):ℂ) ∈ K := by
  have u : conj z ∈ K := mem_algebraicClosure_iff.mpr
    (IsAlgebraic.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
      (mem_algebraicClosure_iff.mp h))
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  exact K.mul_mem h u

public theorem algebraic (k : ℕ) (x : Other × ℕ) : IsAlgebraic ℚ (row k x / π) := by
  have p : coeff (field x.1 k) x.2 ∈ K := by
    rw [← solve_eq]
    exact solve_alg (coefficients_alg _) _ _
  have e : row k x / π = ‖coeff (field x.1 k) x.2‖^2 / (x.2+1) := by
    unfold row
    field_simp
  rw [e]
  apply (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
  apply mem_algebraicClosure_iff.mp
  rw [map_div₀,map_add,map_natCast,map_one]
  exact K.div_mem (norm_square_alg p) (K.add_mem (K.natCast_mem _) K.one_mem)

end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
