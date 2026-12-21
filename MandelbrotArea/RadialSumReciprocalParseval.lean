module

public import MandelbrotArea.RadialSumReciprocalEnergy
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
import all Ray.Koebe.DiskArea

/-!
# Dirichlet integral on interior disks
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

/-- Polar-coordinate formula without an injectivity requirement.
Use the coefficient integral from Ray.Koebe.DiskArea before change of variables. -/
public theorem series (a : AnalyticOnNhd ℂ f (ball 0 1)) (r0 : 0 ≤ r) (r1 : r < 1) :
    HasSum (fun j ↦ π * j * ‖coeff f j‖ ^ 2 * r ^ (2*j))
      (∫ z in ball (0:ℂ) r, ‖deriv f z‖ ^ 2) := by
  have h := DiskArea.hasSum_disk a.deriv r0 r1
  rw [DiskArea.integral_ball_eq (fun z ↦ ‖deriv f z‖^2) ((a.deriv.continuousOn.norm.pow 2).mono
    (Metric.closedBall_subset_ball r1)) r0, ← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_mul,
    sub_zero]
  convert h using 1
  funext n
  simp only [DiskArea.coeff_deriv, norm_mul, Complex.norm_natCast]
  simp only [DiskArea.coeff,coeff]
  push_cast
  field_simp
  ring

public theorem inner_series (a : AnalyticOnNhd ℂ f (ball 0 1)) (r0 : 0 ≤ r) (r1 : r < 1) :
    (∫⁻ z in ball (0:ℂ) r, ENNReal.ofReal (‖deriv f z‖ ^ 2)) =
      ∑' j : ℕ, ENNReal.ofReal (π * j * ‖coeff f j‖ ^ 2 * r ^ (2*j)) := by
  have h := series a r0 r1
  have it : IntegrableOn (fun z ↦ ‖deriv f z‖^2) (ball (0:ℂ) r) :=
    (((a.deriv.continuousOn.norm.pow 2).mono (Metric.closedBall_subset_ball r1)
      ).integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  rw [← ofReal_integral_eq_lintegral_ofReal it (Eventually.of_forall (fun z ↦ sq_nonneg _)),
    ← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h.summable]

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
