module

public import MandelbrotArea.RadialSumQuadraticEarly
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
# Tail bounds for actual area and absolute approximation error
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

public lemma early_error (g : BoundedCollar U δ M)
    (d : 16*(n:ℝ)*ratio v ≤ δ) :
    |early U v n-earlyModel U v n| ≤ 2880*π*M^2*n^3*discount 6 v := by
  have t := ratio_positive v
  have l : 0 ≤ discount 6 v := by unfold discount; positivity
  rw [early,earlyModel,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (2880*π*M^2*n^2*discount 6 v) ?_).trans_eq ?_
  · intro i e
    have k : i+1 ≤ n := Finset.mem_range.mp e
    have m : 16*((i+1:ℕ):ℝ)*ratio v ≤ δ := by
      refine le_trans ?_ d
      gcongr
    exact (area_error g m).trans (by gcongr)
  rw [Finset.card_range,nsmul_eq_mul]
  ring

public theorem early_total (g : BoundedCollar U δ M) (t : 0 < q)
    (d : 16*(n:ℝ) ≤ δ*q^2) (S : Finset Turn) (b : ∀ v ∈ S, q < orderOf v.val) :
    ∑ v ∈ S, early U v n ≤ 98*π*M^2*n^2/(q:ℝ)^2 := by
  refine (Finset.sum_le_sum fun v e ↦ early_bound g (order_window t (b v e) d le_rfl)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (denominator_tail (show 0 < 2 by decide) t S b)
    (show 0 ≤ 196*π*M^2*n^2 by positivity)).trans_eq ?_
  norm_num
  ring

public theorem early_total_error (g : BoundedCollar U δ M) (t : 0 < q)
    (d : 16*(n:ℝ) ≤ δ*q^2) (S : Finset Turn) (b : ∀ v ∈ S, q < orderOf v.val) :
    ∑ v ∈ S, |early U v n-earlyModel U v n| ≤ 720*π*M^2*n^3/(q:ℝ)^4 := by
  refine (Finset.sum_le_sum fun v e ↦ early_error g (order_window t (b v e) d le_rfl)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (denominator_tail (show 0 < 4 by decide) t S b)
    (show 0 ≤ 2880*π*M^2*n^3 by positivity)).trans_eq ?_
  norm_num
  ring

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
