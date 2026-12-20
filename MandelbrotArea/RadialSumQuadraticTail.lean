module

public import MandelbrotArea.RadialSumQuadraticDenominator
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

/-!
# All power tails over exact orders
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

public theorem denominator_range (u : 0 < p) (t : 0 < q)
    (b : q ≤ n) (S : Finset Turn)
    (h : ∀ v ∈ S, q < orderOf v.val ∧ orderOf v.val ≤ n) :
    (∑ v ∈ S, discount (p+2) v) + 1/((p:ℝ)*(n:ℝ)^p) ≤ 1/((p:ℝ)*(q:ℝ)^p) := by
  induction n, b using Nat.le_induction generalizing S with
  | base =>
    have e : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v a ↦
      (h v a).1.not_ge (h v a).2
    simp [e]
  | succ n l ih =>
    let P := fun v : Turn ↦ orderOf v.val = n+1
    have a := denominator_cost u (t.trans_le l) (S.filter P)
      (fun _ e ↦ (Finset.mem_filter.mp e).2)
    have d := ih (S.filter fun v ↦ ¬ P v) (by
      intro v e
      obtain ⟨y,g⟩ := Finset.mem_filter.mp e
      exact ⟨(h v y).1,Nat.le_of_lt_succ ((h v y).2.lt_of_ne g)⟩)
    rw [← Finset.sum_filter_add_sum_filter_not S P,Nat.cast_succ]
    linarith only [a,d]

public theorem denominator_tail (u : 0 < p) (t : 0 < q)
    (S : Finset Turn) (h : ∀ v ∈ S, q < orderOf v.val) :
    (∑ v ∈ S, discount (p+2) v) ≤ 1/((p:ℝ)*(q:ℝ)^p) := by
  let n := max q (S.sup fun v ↦ orderOf v.val)
  have d := denominator_range (n:=n) u t (le_max_left _ _) S
    (fun v e ↦ ⟨h v e,le_max_of_le_right (Finset.le_sup (f:=fun v ↦ orderOf v.val) e)⟩)
  exact (le_add_of_nonneg_right (by positivity)).trans d

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
