module

public import MandelbrotArea.RadialSumQuadraticReachChart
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

/-!
# Uniform control of the first two derivatives in a parent collar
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

/-- A bound on the two derivatives throughout a fixed parent collar. -/
public structure BoundedCollar (U : ↑components) (δ M : ℝ) : Prop extends Collar U δ where
  positive : 0 < M
  slope : ∀ z ∈ closedBall (0:ℂ) (1+δ), ‖deriv (extended U) z‖ ≤ M
  curvature : ∀ z ∈ closedBall (0:ℂ) (1+δ), ‖deriv (deriv (extended U)) z‖ ≤ M

public theorem bounded_collar (U : ↑components) :
    ∃ δ M, BoundedCollar U δ M := by
  obtain ⟨δ,h⟩ := Collar.exists_width U
  have S := isCompact_closedBall (0:ℂ) (1+δ)
  obtain ⟨a,A⟩ := S.exists_bound_of_continuousOn (f := deriv (extended U))
    (fun z e ↦ (h.analytic z e).deriv.continuousAt.continuousWithinAt)
  obtain ⟨b,B⟩ := S.exists_bound_of_continuousOn (f := deriv (deriv (extended U)))
    (fun z e ↦ (h.analytic z e).deriv.deriv.continuousAt.continuousWithinAt)
  exact ⟨δ,max 1 (max a b),h,lt_of_lt_of_le zero_lt_one (le_max_left ..),
    fun z e ↦ (A z e).trans ((le_max_left ..).trans (le_max_right ..)),
    fun z e ↦ (B z e).trans ((le_max_right ..).trans (le_max_right ..))⟩

public lemma BoundedCollar.base (h : BoundedCollar U δ M) (v : Turn) :
    v.val ∈ closedBall (0:ℂ) (1+δ) :=
  mem_closedBall_zero_iff.mpr (by rw [unit_norm]; exact le_add_of_nonneg_right h.pos.le)

public lemma BoundedCollar.speed (h : BoundedCollar U δ M) (v : Turn) :
    ‖velocity U v.val‖ ≤ M := by
  rw [velocity,norm_mul,unit_norm,one_mul]
  exact h.slope _ (h.base v)

public lemma BoundedCollar.inner (_h : BoundedCollar U δ M)
    (l : ‖z-v.val‖ ≤ δ) : z ∈ closedBall (0:ℂ) (1+δ) := by
  have a := norm_le_norm_sub_add z v.val
  rw [unit_norm] at a
  exact mem_closedBall_zero_iff.mpr (by linarith only [a,l])

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
