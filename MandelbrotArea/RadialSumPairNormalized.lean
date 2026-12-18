module

public import MandelbrotArea.RadialSumPairGap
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
# A normalized moment recursion and its period-dependent constants
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

namespace Means

open Bornology

open scoped Classical

public abbrev amount (n : ℕ) := contribution (atPeriod n) (atOrder n)

@[expose] public def weight (n j : ℕ) : ℝ := (localMoment n j:ℝ) / (width n:ℝ)

public lemma weight_nonneg (n j : ℕ) : 0 ≤ weight n j :=
  div_nonneg (by exact_mod_cast local_nonneg n j) (by positivity)

public lemma weight_zero (n : ℕ) : weight n 0 = 1 := by
  rw [weight,local_zero,Rat.cast_natCast,div_self (by exact_mod_cast (width_pos n).ne')]

public lemma weight_bound (n j : ℕ) : weight n j ≤ amount n ^ j := by
  rw [weight,div_le_iff₀ (by exact_mod_cast width_pos n)]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_ratCast,local_eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _h : Pick n, amount n ^ j :=
      Finset.sum_le_sum fun h _ ↦ by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (increment_bound n h) _
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,width,mul_comm]

public lemma width_eq (n : ℕ) :
    width n = (Arithmetic.count (atPeriod n)).factorial ^ 2 := by
  rw [width,Fintype.card_prod,Fintype.card_perm,Arithmetic.count_eq,sq]

public theorem centered (a : 3 ≤ atPeriod n) (b : 0 < j) :
    2^(atPeriod n-2) * weight n j ≤ amount n ^ j := by
  by_cases z : atOrder n = 0
  · have h : amount n = 0 := by rw [amount,contribution,z,Nat.cast_zero,zero_mul]
    have y : weight n j = 0 :=
      le_antisymm ((weight_bound n j).trans_eq (by rw [h,zero_pow b.ne'])) (weight_nonneg n j)
    rw [h,y,mul_zero,zero_pow b.ne']
  have v : 0 < atOrder n := Nat.pos_of_ne_zero z
  have d : 2 < atPeriod n * atOrder n :=
    lt_of_lt_of_le a (Nat.le_mul_of_pos_right _ v)
  rw [weight,← Arithmetic.localData_unpaired]
  by_cases y : j = 1
  · rw [y,local_one (by omega) v d,Rat.cast_zero,zero_div,mul_zero,pow_one]
    exact contribution_nonneg _ _
  obtain ⟨r,e⟩ : ∃ r, j = r+2 := ⟨j-2,by omega⟩
  rw [e,← mul_div_assoc,div_le_iff₀ (by exact_mod_cast width_pos n),width_eq,
    Nat.cast_pow,mul_comm (amount n ^ (r+2))]
  exact local_gap a v r

public lemma amount_nonneg (n : ℕ) : 0 ≤ amount n := contribution_nonneg _ _

public lemma budget_succ (n : ℕ) : budget (n+1) = amount n + budget n := by
  rw [budget,budget,Finset.sum_range_succ]
  unfold amount
  ring

public theorem average_succ (n j : ℕ) :
    (average (n+1) j:ℝ) = ∑ i ∈ Finset.range (j+1),
      weight n i * (average n (j-i):ℝ) * j.choose i := by
  rw [average,joint,count_step]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weight,average]
  push_cast
  ring

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
