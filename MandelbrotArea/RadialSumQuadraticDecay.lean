module

public import MandelbrotArea.RadialSumQuadraticWords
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

/-!
# Geometric tail control for all generations of the quadratic transfer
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

@[expose] public def decay : ℝ := 1-1/bound

public lemma decay_mem : 0 ≤ decay ∧ decay < 1 := by
  have b := zero_lt_one.trans bound_one
  exact ⟨sub_nonneg.mpr (by rw [div_le_iff₀ b,one_mul]; exact bound_one.le),
    sub_lt_self _ (by positivity)⟩

public lemma contract (u : Pair) :
    value u-energy u ≤ decay*value u := by
  have h := zero_lt_one.trans bound_one
  rw [decay,sub_mul,one_mul,one_div,inv_mul_eq_div,sub_le_sub_iff_left,
    div_le_iff₀ h,mul_comm]
  exact value_le u

public theorem partial_estimate (n : ℕ) (u : Pair) :
    Summable (cut n u) ∧ partialValue n u ≤ value u ∧
      value u-partialValue n u ≤ decay^n*value u := by
  induction n generalizing u with
  | zero =>
    have h : cut 0 u = fun _ ↦ 0 := by funext l; simp [cut]
    simp [partialValue,h,value_ge]
  | succ n ih =>
    have hb := value_sum u
    have y : Summable (fun w ↦ partialValue n (shift w u)) :=
      Summable.of_nonneg_of_le (fun w ↦ tsum_nonneg (cut_ge n (shift w u)))
        (fun w ↦ (ih (shift w u)).2.1) hb.summable
    have r := partial_step n u (fun v ↦ (ih v).1) y
    have e : partialValue (n+1) u = _ := r.tsum_eq
    refine ⟨r.summable,?_,?_⟩
    · have d := y.tsum_le_tsum (fun w ↦ (ih (shift w u)).2.1) hb.summable
      rw [hb.tsum_eq] at d
      linarith only [d,e]
    have g := hasSum_le (fun w ↦ (ih (shift w u)).2.2)
      (hb.sub y.hasSum) (hb.mul_left (decay^n))
    rw [pow_succ,mul_assoc]
    have d := mul_le_mul_of_nonneg_left (contract u) (pow_nonneg decay_mem.1 n)
    linarith only [e,g,d]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
