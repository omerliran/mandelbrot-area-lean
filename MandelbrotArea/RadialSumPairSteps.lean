module

public import MandelbrotArea.RadialSumPairRadius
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
# Independent holomorphic pairings for the first n period and order pairs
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

open scoped Classical

public abbrev atPeriod (i : ℕ) := (Nat.unpair i).1
public abbrev atOrder (i : ℕ) := (Nat.unpair i).2
public abbrev Pick (i : ℕ) := Coupling (atPeriod i)
public abbrev States (n : ℕ) := (i : Fin n) → Pick i.val

@[expose] public def increment (i : ℕ) (h : Pick i) :=
  (atOrder i : ℂ) * pairing (chart (atPeriod i) (atOrder i)) h

@[expose] public def point {n : ℕ} (h : States n) := 1 + ∑ i, increment i.val (h i)

@[expose] public def budget (n : ℕ) :=
  1 + ∑ i ∈ Finset.range n, contribution (atPeriod i) (atOrder i)

@[expose] public def splitStates (n : ℕ) : Pick n × States n ≃ States (n+1) :=
  Fin.snocEquiv (fun i : Fin (n+1) ↦ Pick i.val)

public lemma next_point (h : Pick n) (v : States n) :
    point (splitStates n (h,v)) = increment n h + point v := by
  let f := fun i : Fin (n+1) ↦ Pick i.val
  change point (n:=n+1) (Fin.snoc (α:=f) v h) = _
  rw [point,Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_last,Fin.val_castSucc,point]
  ring

public lemma increment_bound (i : ℕ) (h : Pick i) :
    ‖increment i h‖ ≤ contribution (atPeriod i) (atOrder i) := by
  rw [increment,norm_mul,Complex.norm_natCast,chart_eq,contribution]
  exact mul_le_mul_of_nonneg_left (pairing_le _ _) (Nat.cast_nonneg _)

public lemma reserve (n : ℕ) : 1 ≤ budget n :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ contribution_nonneg _ _)

public theorem below (h : States n) : ‖point h - 1‖ ≤ budget n - 1 := by
  rw [point,budget,add_sub_cancel_left,add_sub_cancel_left,← Fin.sum_univ_eq_sum_range]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ increment_bound i.val (h i))

public theorem state_extreme (n : ℕ) : ∃ h : States n, point h = (budget n:ℂ) := by
  choose u e using extremum
  refine ⟨fun i ↦ u (atPeriod i.val),?_⟩
  rw [point,budget,← Fin.sum_univ_eq_sum_range]
  simp only [increment,chart_eq,e,contribution,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]

public lemma budget_limit :
    Tendsto budget atTop (𝓝 (1+volume.real attracting / π)) := by
  have h : HasSum (fun i ↦ contribution (atPeriod i) (atOrder i))
      (volume.real attracting / π) :=
    (Nat.pairEquiv.symm.hasSum_iff (f:=uncurry contribution)).mpr contribution_total
  exact h.tendsto_sum_nat.const_add 1

public lemma budget_le (n : ℕ) : budget n ≤ 1+volume.real attracting / π := by
  have h : HasSum (fun i ↦ contribution (atPeriod i) (atOrder i))
      (volume.real attracting / π) :=
    (Nat.pairEquiv.symm.hasSum_iff (f:=uncurry contribution)).mpr contribution_total
  rw [budget,← h.tsum_eq]
  exact add_le_add le_rfl (h.summable.sum_le_tsum _ (fun _ _ ↦ contribution_nonneg _ _))

end TracePair

end
end MandelbrotArea.Periods.RadialSum
