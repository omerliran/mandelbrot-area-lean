module

public import MandelbrotArea.RadialSumLogCommonExamples
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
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
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Reciprocal power movements averaged over all multipliers of a fixed order dividing q
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Common

open Gap

@[expose] public def average (j p q : ℕ) (z : ℂ) :=
  (∑ i ∈ Finset.range q, change j p (z * rotor q ^ i)) / (q:ℂ)

public lemma filtered_sum (j : ℕ) (u : 1 < p) (h : 0 < q) (b : ‖z‖ ≤ 1) :
    HasSum (fun k ↦ if q ∣ k+1 then row j p (k+1) * z^(k+1) else 0)
      (average j p q z) := by
  have s (i : ℕ) (_ : i ∈ Finset.range q) :=
    block_series j u (show ‖z * rotor q ^ i‖ ≤ 1 by rw [norm_mul,unit h,mul_one]; exact b)
  refine ((hasSum_sum s).div_const (q:ℂ)).congr_fun fun k ↦ ?_
  simp only [mul_pow,← mul_assoc]
  rw [← Finset.mul_sum,Affine.roots_moment h]
  split
  · rw [mul_div_cancel_right₀ _ (by exact_mod_cast h.ne')]
  simp

public theorem average_sum (j : ℕ) (u : 1 < p) (h : 0 < q) (b : ‖z‖ ≤ 1) :
    HasSum (fun k ↦ row j p (q*(k+1)) * z^(q*(k+1)))
      (average j p q z) := by
  let f := fun k : ℕ ↦ q*(k+1)-1
  have y (i : ℕ) : f i + 1 = q*(i+1) :=
    Nat.sub_add_cancel (Nat.mul_pos h (Nat.succ_pos i))
  have v : Injective f := by
    intro i k e
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left h (by rw [← y,← y,e]))
  have a (m : ℕ) (d : m ∉ range f) :
      (if q ∣ m+1 then row j p (m+1) * z^(m+1) else 0) = 0 := by
    apply ite_eq_right
    rintro ⟨k,e⟩
    cases k with
    | zero => simp at e
    | succ k => exact d ⟨k,by rw [show f k = q*(k+1)-1 from rfl,← e,Nat.add_sub_cancel]⟩
  refine ((v.hasSum_iff a).mpr (filtered_sum j u h b)).congr_fun fun i ↦ ?_
  rw [comp_apply,y,ite_eq_left (dvd_mul_right _ _)]

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
