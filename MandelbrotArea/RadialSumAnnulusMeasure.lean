module

public import MandelbrotArea.RadialSumAnnulusDensity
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
/-!
# Joint area bound for a holomorphic family with a prescribed density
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

public lemma Valence.weighted_sheets (v : Valence I Y d) (u : ∀ i, Sheets (Y i) (W i))
    (a : ∀ i, AnalyticOnNhd ℂ (Y i) (ball 0 1)) (b : Measurable φ) (n : ℕ) :
    (∑ i ∈ I, ∑ j ∈ Finset.range n, ∫⁻ z in Y i '' W i j, φ z) ≤
      (d:ℝ≥0∞)*(∫⁻ z, φ z) := by
  let Z (e : ι × ℕ) := Y e.1 '' W e.1 e.2
  have M (e : ι × ℕ) : MeasurableSet (Z e) := (u e.1).image (a e.1) e.2
  have J := lintegral_mono (μ:=volume) (v.density (φ:=φ) u n)
  rw [lintegral_finsetSum _ (f:=fun e ↦ (Z e).indicator φ)
    (fun e _ ↦ b.indicator (M e)),lintegral_const_mul _ b] at J
  simp only [lintegral_indicator (M _),Finset.sum_product] at J
  exact J

/-- The weight may come from different branches of a primitive,
provided the squared derivative has the same density. -/
public theorem Valence.weighted_energy (v : Valence I Y d)
    (a : ∀ i, AnalyticOnNhd ℂ (Y i) (ball 0 1)) (b : Measurable φ)
    (u : ∀ i, ∀ z ∈ ball (0:ℂ) 1, ENNReal.ofReal (‖deriv (G i) z‖^2) =
      ENNReal.ofReal (‖deriv (Y i) z‖^2)*φ (Y i z)) :
    (∑ i ∈ I, energy (G i)) ≤ (d:ℝ≥0∞)*(∫⁻ z, φ z) := by
  choose P h using fun i ↦ sheets (a i)
  let F (i : ι) (n : ℕ) := ∑ j ∈ Finset.range n, ∫⁻ z in Y i '' P i j, φ z
  have m (i : ι) : Monotone (F i) := fun _ _ l ↦
    Finset.sum_le_sum_of_subset (Finset.range_mono l)
  have e (i : ι) : energy (G i) = ⨆ n, F i n := by
    rw [(h i).change (a i) (u i),ENNReal.tsum_eq_iSup_nat]
  simp only [e]
  rw [ENNReal.finsetSum_iSup_of_monotone m]
  exact iSup_le (v.weighted_sheets h a b)

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
