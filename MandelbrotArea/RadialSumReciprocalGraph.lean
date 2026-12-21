module

public import MandelbrotArea.RadialSumReciprocalFiber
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
# Analytic dependence of the parent polynomial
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

public lemma table_analytic (p m j : ℕ) (a : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun x ↦ Moving.table (fun k ↦ Moving.power p k (f x)) m j) z := by
  induction m generalizing j with
  | zero =>
    simp only [Moving.table]
    exact analyticAt_const
  | succ m ih =>
    simp only [Moving.table]
    by_cases e : j = 0
    · simp only [ite_eq_left e]
      exact analyticAt_const
    simp only [ite_eq_right e]
    apply AnalyticAt.div_const
    apply AnalyticAt.neg
    apply Finset.analyticAt_fun_sum
    intro i _
    apply (ih i).mul
    unfold Moving.power
    apply Finset.analyticAt_fun_sum
    intro k _
    exact analyticAt_const.mul (a.pow _)

public lemma fiber_analytic (p : ℕ) (a : AnalyticAt ℂ f z) (b : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun x ↦ (fiber p (f x)).eval (g x)) z := by
  simp only [fiber,Moving.recover,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (table_analytic _ _ _ a).mul (b.pow i)

public lemma root_near (U : ↑components) (h : ‖w‖ ≤ 1) :
    ∀ᶠ a in 𝓝 w, (fiber (period U) a).eval (extended U a) = 0 := by
  filter_upwards [Moving.near_power (period_pos U) h] with a t
  let u : TracePair.Node (period U) := ⟨U,Collar.mem_block.mpr rfl⟩
  rw [fiber,Arithmetic.count_eq,Moving.recover_eq (fun v : TracePair.Node (period U) ↦
    extended v.val a) _ t,Moving.monicPart,Lagrange.eval_nodal]
  exact Finset.prod_eq_zero (Finset.mem_univ u) (sub_self _)

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
