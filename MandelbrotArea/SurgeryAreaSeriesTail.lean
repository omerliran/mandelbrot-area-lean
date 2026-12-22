module

public import MandelbrotArea.SurgeryAreaSeriesSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Ray.Misc.Complex

import Mathlib.Analysis.Calculus.Deriv.Prod

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform area remainders for countably many disjoint pieces
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace AreaSeries
open Real (circleAverage)
open Perturbation (Atlas)
open AtlasMotion
open scoped ENNReal
open TimeEnergy
open Susceptibility.Phase.Blocks.KernelModulus
open scoped ComplexConjugate
variable {U G : ↑components} {S W : Set ℂ} {h : ℂ ≃ₜ ℂ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
variable {T : ℂ → ℂ × ℂ → ℂ} {D : ℂ → ℂ → ℂ} {A₀ : Atlas T}
  {e b t₀ α β p₀ : ℂ} {r₀ t₁ h₀ : ℝ} {j₀ : Atlas.Label} {Y : ℂ × ℂ → ℂ}
@[expose] public def error (A : Atlas T) (e : ℂ) (n : ℕ) (S : Set ℂ) :=
  volume.real (move A e '' S) - ∑ j ∈ Finset.range n, term A e S j

/-- Every total-degree truncation works on the same disk. -/
public theorem remainder (A : Atlas T) (p : ‖e‖ < 1) (n : ℕ) (u : MeasurableSet S)
    (m : S ⊆ attracting) :
    ‖error A e n S‖ ≤ cap A S * (‖e‖^n/(1-‖e‖)) := by
  have d := ((hasSum_geometric_of_lt_one (norm_nonneg _) p).mul_left (‖e‖^n)).mul_left (cap A S)
  rw [div_eq_mul_inv]
  refine ((hasSum_nat_add_iff' n).mpr (area_series A p u m)).norm_le_of_bounded d ?_
  intro j
  have t := term_le A e (j+n) u m
  rw [pow_add,mul_comm (‖e‖^j)] at t
  exact t

public theorem cap_additive {ι : Type*} [Countable ι] (A : Atlas T) {P : ι → Set ℂ}
    (u : ∀ i, MeasurableSet (P i)) (m : ∀ i, P i ⊆ attracting)
    (d : Pairwise (Disjoint on P)) :
    HasSum (fun i ↦ cap A (P i)) (cap A (⋃ i, P i)) :=
  hasSum_integral_iUnion u d ((full_integrable A).mono_set (iUnion_subset m))

public theorem family_error {ι : Type*} [Countable ι] (A : Atlas T)
    (p : ‖e‖ < 1) (n : ℕ) {P : ι → Set ℂ} (u : ∀ i, MeasurableSet (P i))
    (m : ∀ i, P i ⊆ attracting) (d : Pairwise (Disjoint on P)) :
    Summable (fun i ↦ ‖error A e n (P i)‖) ∧
      ∑' i, ‖error A e n (P i)‖ ≤ 16*π * (‖e‖^n/(1-‖e‖)) := by
  have a := (cap_additive A u m d).mul_right (‖e‖^n/(1-‖e‖))
  have v := fun i ↦ remainder A p n (u i) (m i)
  have w := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) v a.summable
  refine ⟨w,le_trans ((w.tsum_le_tsum v a.summable).trans_eq a.tsum_eq) ?_⟩
  exact mul_le_mul_of_nonneg_right (cap_le A (iUnion_subset m))
    (div_nonneg (by positivity) (sub_nonneg.mpr p.le))
end AreaSeries

end
end MandelbrotArea.Periods.Surgery
