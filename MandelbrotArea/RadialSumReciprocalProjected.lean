module

public import MandelbrotArea.RadialSumReciprocalDiscrepancy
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
# An area approximation with summable coefficients in both indices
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

@[expose] public def projected (U : ↑components) (v : Turn) (j : ℕ) :=
  π*j*‖linear U v j‖^2

public theorem projected_eq (U : ↑components) (v : Turn) (j : ℕ) :
    projected U v j = π*rootWeight U v*mode (normalized (U,v)) j := by
  rw [projected,linear,norm_mul,norm_mul,mul_pow,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (ratio_positive v).le,ratio_power,root_weight,mode]
  ring

public theorem value_eq (U : ↑components) (v : Turn) (j : ℕ) :
    projected U v j = π*‖velocity U v.val‖^2*mode (value (U,v)) j := by
  rw [projected_eq,root_weight,← mode_eq (U,v) j,← ratio_power v 2]
  ring

public theorem projected_le (g : BoundedCollar U δ M) (v : Turn) (j : ℕ) :
    projected U v j ≤ π*M^2*mode (value (U,v)) j := by
  rw [value_eq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (norm_nonneg _) (g.speed v) _) Real.pi_pos.le) (mode_nonneg _ _)

/-- No truncation in either attachment order or Taylor index. -/
public theorem projected_total (g : BoundedCollar U δ M) :
    Summable (fun x : Turn × ℕ ↦ projected U x.1 x.2) ∧
      (∑' x : Turn × ℕ, projected U x.1 x.2) ≤ π*M^2*Arithmetic.count (period U) := by
  have h := one_parent U
  have e := h.1.mul_left (π*M^2)
  have a : Summable (fun x : Turn × ℕ ↦ projected U x.1 x.2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by unfold projected; positivity)
      (fun _ ↦ projected_le g _ _) e
  refine ⟨a,(a.tsum_le_tsum (fun _ ↦ projected_le g _ _) e).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h.2 (by positivity)

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
