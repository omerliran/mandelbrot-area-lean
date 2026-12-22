module

public import MandelbrotArea.SurgeryAreaSeriesPair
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
# Local energy budgets for arbitrary measurable selections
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
@[expose] public def cap (A : Atlas T) (S : Set ℂ) := ∫ z in S, full A z

public lemma cap_nonneg (A : Atlas T) (S : Set ℂ) : 0 ≤ cap A S :=
  integral_nonneg (full_nonneg A)

public lemma cap_le (A : Atlas T) (m : S ⊆ attracting) : cap A S ≤ 16*π :=
  le_trans (setIntegral_mono_set (full_integrable A)
    (Eventually.of_forall (full_nonneg A)) m.eventuallyLE) (full_le A)

public lemma part_continuous (A : Atlas T) (e : ℂ) (n : ℕ) :
    ContinuousOn (part A e n) attracting := by
  have u (k : ℕ) : ContinuousOn (step A e k) attracting :=
    (row_analytic A k).continuousOn.mul continuousOn_const
  exact Complex.continuous_re.comp_continuousOn
    (continuousOn_finsetSum (Finset.range (n+1)) fun i _ ↦ (u i).mul (u (n-i)).star)

public lemma part_integrable (A : Atlas T) (e : ℂ) (n : ℕ) :
    IntegrableOn (part A e n) attracting := by
  refine ((full_integrable A).integrable.mul_const (‖e‖^n)).mono'
    ((part_continuous A e n).aestronglyMeasurable attracting_open.measurableSet) ?_
  exact (ae_restrict_mem attracting_open.measurableSet).mono fun _ h ↦ part_le A e n h

public theorem part_norm (A : Atlas T) (e : ℂ) (n : ℕ)
    (u : MeasurableSet S) (m : S ⊆ attracting) :
    (∫ z in S, ‖part A e n z‖) ≤ cap A S * ‖e‖^n := by
  rw [cap,← integral_mul_const]
  exact integral_mono_ae ((part_integrable A e n).mono_set m).integrable.norm
    (((full_integrable A).mono_set m).integrable.mul_const _)
    ((ae_restrict_mem u).mono fun _ h ↦ part_le A e n (m h))
end AreaSeries

end
end MandelbrotArea.Periods.Surgery
