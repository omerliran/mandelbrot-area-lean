module

public import MandelbrotArea.RadialSumWindowReverse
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
# Reversed summation for the nonlinear correction after period two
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

namespace Windows
variable {F G : Finset ℕ} {u v₀ : ℕ → ℂ} {D₀ : Finset (ℕ × ℕ)}
variable {ξ : ↑components → ℂ}

/-- Cell in the residual after the two explicit charts are removed. -/
@[expose] public def tailCell (x : ℕ × ℕ) (U : ↑components) :=
  if 2 < period U then delta (4/3) U x else 0

public lemma tail_extract (x : ℕ × ℕ) (U : ↑components) :
    tailCell x U = delta (4/3) U x -
      (if U = first then delta (4/3) first x else 0) -
      (if U = Quadratic.disk then delta (4/3) Quadratic.disk x else 0) := by
  by_cases h : U = first
  · subst U
    simp [tailCell,first_period,disk_ne.symm]
  by_cases l : U = Quadratic.disk
  · subst U
    simp [tailCell,disk_period,disk_ne]
  have p := period_pos U
  have d : period U ≠ 2 := fun y ↦ l (Candidate.Four.two_unique y disk_period)
  have e := mt (@only_first U).mp h
  simp [tailCell,show 2 < period U by omega,h,l]

public theorem tail_components (x : ℕ × ℕ) :
    HasSum (tailCell x) ((∑' U, delta (4/3) U x)-delta (4/3) first x-
      delta (4/3) Quadratic.disk x) :=
  ((((delta_cell scale_four_thirds x).hasSum).sub (hasSum_ite_eq first
    (delta (4/3) first x))).sub (hasSum_ite_eq Quadratic.disk
      (delta (4/3) Quadratic.disk x))).congr_fun (tail_extract x)

public theorem tail_pairs :
    HasSum (fun x ↦ ∑' U, tailCell x U) ((volume.real attracting:ℂ)-start) := by
  rw [start_eq,Complex.ofReal_add,← sub_sub]
  exact (((reverse_all scale_four_thirds).sub (delta_sum scale_four_thirds first)).sub
    (delta_sum scale_four_thirds Quadratic.disk)).congr_fun
      (fun x ↦ (tail_components x).tsum_eq)

public theorem unweighted_pairs :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * (start + ∑' x, ∑' U, tailCell x U) := by
  have y := moment_zero
  simp only [moment,pow_zero,one_mul] at y
  rw [y,tail_pairs.tsum_eq,add_sub_cancel]
end Windows

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
