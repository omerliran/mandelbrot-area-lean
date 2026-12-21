module

public import MandelbrotArea.RadialSumAnnulusAlgebraic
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
# Logarithmic moment bound on the entire attracting locus outside period two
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

public theorem exclude (a : c ∈ rest) : 1 < ‖scale c‖ := by
  by_contra! e
  have d : scale c ∈ closure (ball (0:ℂ) 1) := by
    rwa [closure_ball _ one_ne_zero,mem_closedBall_zero_iff]
  let f := fun w : ℂ ↦ -1+w/4
  have m : f (scale c) ∈ rest := by
    rwa [show f (scale c) = c by unfold scale f; ring]
  have h := (show Continuous f by unfold f; fun_prop).continuousAt.eventually
    (open_rest.eventually_mem m)
  obtain ⟨w,k,b⟩ := mem_closure_iff_nhds.mp d _ h
  have u : f w ∈ rest := k
  apply u.2
  apply two_disk
  rw [show scale (f w) = w by unfold scale f; ring]
  exact mem_ball_zero_iff.mp b

@[expose] public def ringWeight (k : ℕ) :=
  (Ioc (1:ℝ) 12).indicator (fun x ↦ (x⁻¹ ^ 2)^k)

public lemma ring_nonneg (k : ℕ) (x : ℝ) : 0 ≤ ringWeight k x :=
  Set.indicator_nonneg (fun _ _ ↦ pow_nonneg (sq_nonneg _) _) _

public theorem dilate (k : ℕ) :
    (∫ w in scale '' rest, ringWeight k ‖w‖) = 16 * moment k := by
  have h (z : ℂ) : HasDerivAt scale 4 z := by
    exact (((hasDerivAt_id' z).add_const 1).const_mul (4:ℂ)).congr_deriv (mul_one _)
  have a : Injective scale := by
    intro c d e
    exact add_right_cancel (mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0) e)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume open_rest.measurableSet
    (fun z _ ↦ ((h z).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
    a.injOn,moment,← integral_const_mul]
  apply setIntegral_congr_fun open_rest.measurableSet
  intro z v
  have b : ‖scale z‖ ∈ Ioc 1 12 := ⟨exclude v,(annular v).2⟩
  simp only [ringWeight,indicator_of_mem b,weight,Complex.fderiv_det (h z).differentiableAt,
    (h z).deriv,abs_sq,smul_eq_mul]
  norm_num

public theorem first_bound : moment 1 ≤ π*Real.log 12/8 := by
  have a : ringWeight 1 = cylindrical 12 := by simp [ringWeight,cylindrical]
  have m := setIntegral_le_integral (s:=scale '' rest) (cylindrical_integrable 12) (by
    refine Eventually.of_forall fun z ↦ ?_
    rw [← a]
    exact ring_nonneg _ _)
  rw [cylindrical_integral (by norm_num),← a,dilate] at m
  linarith only [m]

end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
