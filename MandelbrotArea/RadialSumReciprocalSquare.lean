module

public import MandelbrotArea.RadialSumReciprocalAreaError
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
# Effective square error with no frequency truncation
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

/-- The contribution to squared error for the positive Taylor modes.
This ignores translations, as does the area functional. -/
@[expose] public def error (U : ↑components) (v : Turn) (j : ℕ) :=
  π * ‖coeff (extended (target (U,v))) j - linear U v j‖^2

public lemma total_cost (U : ↑components) (v : Turn) (j : ℕ) :
    j * error U v j ≤ 2*(modeArea U v j+projected U v j) := by
  rw [error,Quadratic.mode_eq,projected]
  have a (x y : ℂ) : ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      (by nlinarith only [sq_nonneg (‖x‖-‖y‖)])
  linarith only [mul_le_mul_of_nonneg_left (a (coeff (extended (target (U,v))) j)
    (linear U v j)) (show 0 ≤ π*j by positivity)]

public theorem square_tail (g : BoundedCollar U δ M) (Q : 0 < q) {N : ℝ}
    (u : 0 < N) (d : 16*N ≤ δ*q^2)
    (F : Finset (Turn × ℕ)) (h : ∀ x ∈ F, q < orderOf x.1.val ∧ 0 < x.2) :
    (∑ x ∈ F, error U x.1 x.2) ≤
      4704*π*M^2*N^3/(q:ℝ)^6 + 2*budget U M/N := by
  refine (two_ranges (D:=error U)
    g Q (show 0 < 6 by decide) (show 0 ≤ 28224*π*M^2*N^2 by positivity)
    (show 0 ≤ 2/N by positivity) u.le ?_ ?_ F h).trans_eq ?_
  · intro v a j l b
    unfold error
    have r := ratio_positive v
    have m := g.positive
    have y := (discrepancy g l (window Q a d b)).trans
      (show 168*M*j*ratio v^2 ≤ 168*M*N*ratio v^2 by gcongr)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) y 2)
      Real.pi_pos.le).trans_eq ?_
    rw [show (6+2:ℕ) = 2*4 by decide,← ratio_power]
    ring
  · intro v j b
    rw [div_mul_eq_mul_div,le_div_iff₀ u,mul_comm]
    exact (mul_le_mul_of_nonneg_right b.le
      (show 0 ≤ error U v j by unfold error; positivity)).trans (total_cost U v j)
  push_cast
  ring

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
