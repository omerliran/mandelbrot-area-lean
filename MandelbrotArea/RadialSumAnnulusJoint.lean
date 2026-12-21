module

public import MandelbrotArea.RadialSumReciprocalRates
public import MandelbrotArea.RadialSumBarrier
public import MandelbrotArea.MultiplierProjection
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
# A periodic point over the entire child disk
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

public lemma analytic_pair (P : MvPolynomial Bool ℂ) (a : AnalyticAt ℂ f z)
    (b : AnalyticAt ℂ g z) : AnalyticAt ℂ (fun x ↦ applyPair P (f x) (g x)) z := by
  unfold applyPair
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact analyticAt_const
  | add P Q x y =>
    simp only [map_add]
    exact x.add y
  | mul_X P i x =>
    simp only [map_mul,MvPolynomial.eval_X]
    cases i
    · exact x.mul b
    exact x.mul a

public lemma equation_near (U : ↑components) (h : ‖w‖ ≤ 1) :
    ∀ᶠ z in 𝓝 w, NeutralCycle.equation (period U) z (extended U z) = 0 := by
  have i : w ∈ ball (0:ℂ) (1+Collar.width U) :=
    mem_ball_zero_iff.mpr (h.trans_lt (lt_add_of_pos_right _ (Collar.spec U).pos))
  filter_upwards [isOpen_ball.mem_nhds i] with z e
  obtain ⟨y,a⟩ := (Collar.spec U).equation _ (ball_subset_closedBall e)
  rw [cycleSystem,Prod.mk.injEq,sub_eq_zero,Nat.sub_add_cancel (period_pos U)] at a
  exact (NeutralCycle.equation_iff (period_pos U)).mpr ⟨y,a⟩

/-- The old multiplier still comes from an actual periodic point at
every interior parameter of the new component. -/
public theorem periodic (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) :
    ∃ y : ℂ, (orbit (extended V z) y (period U)).1 = y ∧
      (orbit (extended V z) y (period U)).2 = R z := by
  have c : Tendsto R (𝓝 1) (𝓝 v.val) := h.attachment ▸ h.regular.continuousAt
  have J : (fun x ↦ NeutralCycle.equation (period U) (R x) (extended V x)) =ᶠ[𝓝 1]
      fun _ ↦ 0 := by
    filter_upwards [c.eventually (equation_near U h.unit.le),h.near] with x a b
    exact (congrArg (NeutralCycle.equation (period U) (R x)) b.symm).trans a
  have A : AnalyticOnNhd ℂ (fun x ↦ NeutralCycle.equation (period U) (R x) (extended V x))
      (reach ‖z‖) := by
    intro x y
    apply analytic_pair _ (reach_analytic h (mem_ball_zero_iff.mp e) x y)
    rcases reach_cases (mem_ball_zero_iff.mp e) y with rfl|⟨u,_⟩
    · exact at_circle V norm_one.le
    exact at_circle V (mem_ball_zero_iff.mp u).le
  exact (NeutralCycle.equation_iff (period_pos U)).mp
    (A.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (reach_connected (norm_nonneg _)) (reach_root _) J
      (show z ∈ reach ‖z‖ from Or.inl (mem_closedBall_zero_iff.mpr le_rfl)))

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
