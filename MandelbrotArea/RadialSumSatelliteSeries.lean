module

public import MandelbrotArea.RadialSumSatelliteBox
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

/-!
# Joint summability of the complete weighted coefficient series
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

namespace High
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}

public theorem series (g : Ready U Q δ M) {F : Above Q → ℂ → ℂ}
    (a : ∀ i, AnalyticOnNhd ℂ (F i) (ball 0 1))
    (b : ∀ i, ∀ z ∈ ball (0:ℂ) 1, ‖deriv (F i) z‖ ≤ C*‖deriv (coord U i) z‖) :
    Summable (fun e : Above Q × ℕ ↦ mode (F e.1) e.2) ∧
      (∑' e : Above Q × ℕ, mode (F e.1) e.2) ≤ C^2*(2*span U Q) := by
  have B (s : Finset (Above Q × ℕ)) : (∑ e ∈ s, mode (F e.1) e.2) ≤ C^2*(2*span U Q) := by
    have l : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) := fun e h ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ h,Finset.mem_image_of_mem _ h⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg l (fun _ _ _ ↦ mode_nonneg _ _)).trans ?_
    rw [Finset.sum_product]
    exact box g a b _ _
  have h : Summable (fun e : Above Q × ℕ ↦ mode (F e.1) e.2) :=
    summable_of_sum_le (fun _ ↦ mode_nonneg _ _) B
  exact ⟨h,h.tsum_le_of_sum_le B⟩

/-- Linear approximation in the reciprocal coordinate, normalized at contact. -/
@[expose] public def model (U : ↑components) (v : Turn) (z : ℂ) :=
  velocity U v.val * (1-v.val*value (U,v) z)

@[expose] public def error (U : ↑components) (v : Turn) (z : ℂ) :=
  extended (target (U,v)) z - model U v z

public lemma model_analytic (U : ↑components) (v : Turn) :
    AnalyticOnNhd ℂ (model U v) (ball 0 1) :=
  fun z a ↦ analyticAt_const.mul (analyticAt_const.sub
    (analyticAt_const.mul (value_analytic _ z a)))

public lemma error_analytic (U : ↑components) (v : Turn) :
    AnalyticOnNhd ℂ (error U v) (ball 0 1) :=
  fun z a ↦ (at_circle _ (mem_ball_zero_iff.mp a).le).sub (model_analytic U v z a)

end High
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
