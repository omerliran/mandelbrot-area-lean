module

public import MandelbrotArea.RadialSumAnnulusDomain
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
# Inverse moments with a known zeroth contribution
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

@[expose] public def moment (k : ℕ) : ℝ := ∫ c in rest, weight c ^ k

public lemma power_nonneg (k : ℕ) (c : ℂ) : 0 ≤ weight c ^ k :=
  pow_nonneg (sq_nonneg _) _

public lemma power_le (k : ℕ) (h : c ∈ rest) : weight c ^ k ≤ 1 :=
  pow_le_one₀ (sq_nonneg _) (weight_bounds h).2

public lemma measurable_weight : Measurable weight :=
  ((show Continuous scale by unfold scale; fun_prop).norm.measurable.inv.pow_const 2)

public lemma integrable (k : ℕ) : IntegrableOn (fun c ↦ weight c ^ k) rest := by
  have a : IntegrableOn (fun _ : ℂ ↦ (1:ℝ)) rest := integrableOn_const rest_finite
  refine Integrable.mono' a ((measurable_weight.pow_const k).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem open_rest.measurableSet] with c e
  rw [Real.norm_eq_abs,abs_of_nonneg (power_nonneg _ _)]
  exact power_le _ e

public lemma positive (k : ℕ) : 0 ≤ moment k :=
  integral_nonneg (power_nonneg _)

public lemma zero : moment 0 = volume.real rest := by simp [moment]

public theorem area : volume.real attracting = π/16+moment 0 := by
  have a : disk.val ⊆ attracting := by
    rw [← components_cover]
    exact subset_iUnion (fun i : ↑components ↦ i.val) disk
  rw [zero,rest,measureReal_sdiff a (component_open disk.property).measurableSet
    (measure_ne_top_of_subset all_subset Interior.finite_M),Candidate.Four.two_area disk_period]
  ring

public lemma dirichlet (U : ↑components) : AnalyticOnNhd ℂ (extended U) (ball 0 1) :=
  fun _ m ↦ at_circle _ (mem_ball_zero_iff.mp m).le

public lemma image (U : ↑components) : extended U '' ball 0 1 = U.val :=
  (Set.EqOn.image_eq (Arc.restrict U)).trans (Dirichlet.image U)

public lemma one_to_one (U : ↑components) : InjOn (extended U) (ball 0 1) := by
  intro z a w b h
  rw [Arc.restrict U a, Arc.restrict U b] at h
  exact (inverseBranch (central U)).injective a b h

end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
