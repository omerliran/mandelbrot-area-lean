module

public import MandelbrotArea.RadialSumAnnulusHigher
public import MandelbrotArea.PassageLaurent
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
# Inversion in the period-two circle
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

@[expose] public def flip (c : ℂ) := (scale c)⁻¹

@[expose] public def punctured := ball (0:ℂ) 1 \ {0}

public lemma outside (c : ℂ) : c ∈ disk.valᶜ ↔ 1 ≤ ‖scale c‖ := by
  refine ⟨fun h ↦ le_of_not_gt fun i ↦ h (two_disk i),?_⟩
  intro h j
  have b := period_spec disk j
  rw [disk_period,layer_two,Interior.bulb,mem_ball,dist_eq_norm,sub_neg_eq_add] at b
  rw [scale,norm_mul,Complex.norm_ofNat] at h
  linarith only [h,b]

public lemma nonzero (h : c ∈ disk.valᶜ) : scale c ≠ 0 :=
  norm_pos_iff.mp (one_pos.trans_le ((outside c).mp h))

public lemma maps (h : c ∈ disk.valᶜ) : flip c ∈ closedBall (0:ℂ) 1 \ {0} := by
  refine ⟨?_,inv_ne_zero (nonzero h)⟩
  rw [mem_closedBall_zero_iff,flip,norm_inv]
  exact inv_le_one_of_one_le₀ ((outside c).mp h)

public lemma flip_injective : Injective flip := by
  intro c a e
  simp only [flip,scale,inv_inj] at e
  linear_combination e/4

public theorem fill : flip '' disk.valᶜ = closedBall (0:ℂ) 1 \ {0} := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ h ↦ maps h) ?_
  rintro z ⟨p,q⟩
  have v : 0 < ‖z‖ := norm_pos_iff.mpr q
  have d : scale (z⁻¹/4-1) = z⁻¹ := by unfold scale;ring
  refine ⟨z⁻¹/4-1,?_,by rw [flip,d,inv_inv]⟩
  rw [outside,d,norm_inv,one_le_inv₀ v]
  exact mem_closedBall_zero_iff.mp p

public lemma disk_in : disk.val ⊆ attracting := by
  rw [← components_cover]
  exact subset_iUnion _ disk

public lemma punctured_measurable : MeasurableSet punctured :=
  measurableSet_ball.diff (measurableSet_singleton _)
end Inversion
end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
