module

public import MandelbrotArea.RadialSumInversionConcentrationDisk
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
# The matrix of the coefficient test on a finite subset of rows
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

@[expose] public def matrix (k : ℕ) : Index → ℂ := Sum.elim
  (fun j ↦ ((j:ℂ)+1)*(powers (k+1) (j+1):ℂ)/((k:ℂ)+1))
  (fun x ↦ -4*coeff (field x.1 (k+2)) x.2)

@[expose] public def order : Index → ℕ := Sum.elim id Prod.snd

@[expose] public def contribution (P : Polynomial ℂ) (x : Index) : ℝ :=
  ‖∑ k ∈ Finset.range (P.natDegree+1), P.coeff k * matrix k x‖^2 / (order x + 1)

@[expose] public def gap (P : Polynomial ℂ) (J : Finset Index) :=
  total P - ∑ x ∈ J, contribution P x

public theorem entry_eq (P : Polynomial ℂ) (x : Index) :
    entry (value P) x = π*contribution P x := by
  cases x with
  | inl j =>
    change term (pull outer (value P)) j = _
    rw [term,transform_coeff P outer_analytic outer_maps,mul_div_assoc]
    simp only [entry_coeff,contribution,matrix,order,Sum.elim_inl,id_eq]
  | inr x =>
    change term (pull (inner x.1) (value P)) x.2 = _
    rw [term,transform_coeff P (inner_analytic _) (inner_maps _),mul_div_assoc]
    simp only [inner_coeff,contribution,matrix,order,Sum.elim_inr]

public theorem shortfall (P : Polynomial ℂ) (J : Finset Index) :
    (portion (value P) exceptional).toReal ≤ π * gap P J := by
  have H := series (regular P)
  have y := H.summable.sum_le_tsum J (fun x _ ↦ entry_nn _ _)
  rw [H.tsum_eq,norm_eq] at y
  simp only [entry_eq,← Finset.mul_sum] at y
  unfold gap
  linarith only [y]
end Concentration
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
