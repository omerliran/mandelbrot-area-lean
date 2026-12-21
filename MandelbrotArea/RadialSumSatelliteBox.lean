module

public import MandelbrotArea.RadialSumSatelliteAnnulus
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
# Dirichlet bounds without a cutoff on the Taylor modes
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

public lemma domination (h : ∀ z ∈ ball (0:ℂ) 1, ‖deriv f z‖ ≤ C*‖deriv g z‖) :
    energy f ≤ ENNReal.ofReal (C^2)*energy g := by
  unfold energy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_ball
  intro z a
  rw [← ENNReal.ofReal_mul (sq_nonneg C),← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (h _ a) 2)

/-- A derivative bound relative to the reciprocal chart controls
all Taylor modes simultaneously. -/
public lemma box (g : Ready U Q δ M) {F : Above Q → ℂ → ℂ}
    (a : ∀ i, AnalyticOnNhd ℂ (F i) (ball 0 1))
    (b : ∀ i, ∀ z ∈ ball (0:ℂ) 1, ‖deriv (F i) z‖ ≤ C*‖deriv (coord U i) z‖)
    (I : Finset (Above Q)) (J : Finset ℕ) :
    (∑ i ∈ I, ∑ j ∈ J, mode (F i) j) ≤ C^2*(2*span U Q) := by
  have p := span_pos U g.cutoff
  apply le_of_mul_le_mul_left _ Real.pi_pos
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
    mul_nonneg Real.pi_pos.le (Finset.sum_nonneg (fun _ _ ↦ mode_nonneg _ _)))]
  refine (Finset.sum_le_sum (fun i _ ↦ (finite_energy (a i) J).trans (domination (b i)))).trans ?_
  rw [← Finset.mul_sum,mul_left_comm π,ENNReal.ofReal_mul (sq_nonneg C)]
  gcongr
  exact annular g I

end High
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
