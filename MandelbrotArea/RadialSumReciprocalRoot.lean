module

public import MandelbrotArea.RadialSumReciprocalGraph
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

/-!
# Reciprocal parent multipliers throughout the children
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

/-- The contact relation with a given parent polynomial continues
throughout the open child disk. No continuation of an inverse chart
on the entire image of the parent multiplier is needed. -/
public theorem fiber_root (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) : (fiber (period U) (R z)).eval (extended V z) = 0 := by
  have c : Tendsto R (𝓝 1) (𝓝 v.val) := h.attachment ▸ h.regular.continuousAt
  have J : (fun x ↦ (fiber (period U) (R x)).eval (extended V x)) =ᶠ[𝓝 1] fun _ ↦ 0 := by
    filter_upwards [c.eventually (root_near U h.unit.le),h.near] with x a b
    exact (congrArg (fiber (period U) (R x)).eval b.symm).trans a
  have A : AnalyticOnNhd ℂ (fun x ↦ (fiber (period U) (R x)).eval (extended V x))
      (reach ‖z‖) := by
    intro x y
    apply fiber_analytic _ (reach_analytic h (mem_ball_zero_iff.mp e) x y)
    rcases reach_cases (mem_ball_zero_iff.mp e) y with rfl|⟨u,_⟩
    · exact at_circle V norm_one.le
    exact at_circle V (mem_ball_zero_iff.mp u).le
  exact A.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (reach_connected (norm_nonneg _)) (reach_root _) J
    (show z ∈ reach ‖z‖ from Or.inl (mem_closedBall_zero_iff.mpr le_rfl))

@[expose] public def value (e : Edge) (z : ℂ) := (parentBranch e.1 e.2 z)⁻¹

public lemma value_analytic (e : Edge) : AnalyticOnNhd ℂ (value e) (ball 0 1) := by
  intro z h
  have u := branch_contact e.1 e.2
  exact (u.analytic z h).inv (norm_pos_iff.mp (zero_lt_one.trans (u.outside _ h)))

public lemma value_inside (e : Edge) : MapsTo (value e) (ball 0 1) (ball 0 1) := by
  intro z h
  rw [mem_ball_zero_iff,value,norm_inv]
  exact inv_lt_one_of_one_lt₀ ((branch_contact e.1 e.2).outside z h)

public lemma parameter_mem {e : Edge} (t : period e.1 = p)
    (h : z ∈ ball (0:ℂ) 1) (j : value e z = w) :
    extended (target e) z ∈ (fiber p w⁻¹).roots.toFinset := by
  rw [← t,← j,value,inv_inv,Multiset.mem_toFinset,Polynomial.mem_roots (fiber_ne _ _)]
  exact fiber_root (branch_contact e.1 e.2) h

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
