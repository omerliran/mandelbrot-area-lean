module

public import MandelbrotArea.RadialSumInversionMeasure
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

/-!
# Three inverse moment sequences in terms of algebraic entries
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

@[expose] public def exteriorSum (k : ℕ) := ∑' j, π*(rational k j:ℝ)

@[expose] public def whole (k : ℕ) := (π/(k+1)-exteriorSum k)/16

@[expose] public def part (k : ℕ) := ∑' x, row (k+2) x

@[expose] public def difference (k : ℕ) := whole k - part k

public theorem attracting_data : part = data rest := by
  funext k
  exact (total (k+2)).tsum_eq

public theorem defect_data : difference = data exceptional := by
  funext k
  have y := (series (power_analytic k)).tsum_eq
  rw [combined,power_mass,power_portion residual] at y
  rw [difference,whole,exteriorSum,part,(total (k+2)).tsum_eq]
  linarith only [y]

public lemma complement : rest ∪ exceptional = MandelbrotArea.M \ disk.val := by
  have D := disk_in
  have H : attracting ⊆ MandelbrotArea.M := all_subset
  change (attracting \ disk.val) ∪ (MandelbrotArea.M \ attracting) = _
  ext x
  simp only [mem_union,Set.mem_sdiff]
  have e : x ∈ disk.val → x ∈ attracting := fun j ↦ D j
  have u : x ∈ attracting → x ∈ MandelbrotArea.M := fun j ↦ H j
  tauto

public lemma combined_region : Region (MandelbrotArea.M \ disk.val) :=
  ⟨M_measurable.diff (component_open disk.property).measurableSet,sdiff_subset,
    fun _ h ↦ h.2⟩

public theorem complete_data : whole = data (MandelbrotArea.M \ disk.val) := by
  funext k
  have d : Disjoint rest exceptional := disjoint_left.mpr fun _ h e ↦ e.2 h.1
  have y : whole k = part k + difference k := by unfold difference;ring
  rw [y,attracting_data,defect_data,← complement]
  exact (setIntegral_union d exceptional_measurable (others.integrable _)
    (residual.integrable _)).symm
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
