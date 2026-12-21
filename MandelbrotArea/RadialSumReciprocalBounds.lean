module

public import MandelbrotArea.RadialSumReciprocalSplit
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
# Separate bounds on early coefficients and the full sum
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

public theorem projected_gap (g : BoundedCollar U δ M) (v : Turn) (j : ℕ) :
    |modelArea U v j-projected U v j| ≤ 64*π*M^2*j^2*discount 6 v := by
  rcases Nat.eq_zero_or_pos j with rfl|l
  · simp [modelArea,projected]
  have m := g.positive
  have t := ratio_positive v
  have p : 0 ≤ rootWeight U v := sq_nonneg _
  rw [area_predicted,projected_eq,mode,← mul_assoc, mul_right_comm π (rootWeight U v),
    ← mul_sub, abs_mul,abs_of_nonneg (show 0 ≤ π*j*rootWeight U v by positivity)]
  have a := sq_variation (coeff (transition v (parentBranch U v)) j)
    (coeff (normalized (U,v)) j)
  have b := a.trans (mul_le_mul (coefficient_gap U v l)
    (add_le_add (transition_coeff (branch_contact U v) l) (norm_coefficient U v l))
    (by positivity) (by positivity))
  have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (g.speed v) 2)
    (sq_nonneg (ratio v))
  rw [ratio_power,← root_weight] at c
  refine (mul_le_mul (mul_le_mul_of_nonneg_left c (by positivity)) b
    (by positivity) (by unfold discount; positivity)).trans_eq ?_
  rw [← ratio_power v 2,← ratio_power v 3]
  ring

public theorem correction_bound (g : BoundedCollar U δ M)
    (d : 16*(j:ℝ)*ratio v ≤ δ) :
    |correction U v j| ≤ 2944*π*M^2*j^2*discount 6 v := by
  unfold correction
  refine (abs_sub_le _ (modelArea U v j) _).trans ?_
  linarith only [projected_gap g v j,area_error g d]

@[expose] public def budget (U : ↑components) (M : ℝ) :=
  volume.real attracting + π*M^2*Arithmetic.count (period U)

public lemma mass_total (g : BoundedCollar U δ M) (F : Finset (Turn × ℕ)) :
    (∑ x ∈ F, (modeArea U x.1 x.2 + projected U x.1 x.2)) ≤ budget U M := by
  have a := actual_total U
  have b := projected_total g
  rw [Finset.sum_add_distrib]
  exact add_le_add ((a.1.sum_le_tsum F (fun _ _ ↦ by rw [Quadratic.mode_eq]; positivity)).trans a.2)
    ((b.1.sum_le_tsum F (fun _ _ ↦ by unfold projected; positivity)).trans b.2)

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
