module

public import MandelbrotArea.RadialSumCandidateGridFastSound
public import MandelbrotArea.RadialSumCandidateGridTwoWeight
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
# Combining two disjoint ranges of periods in a selected sum
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid.Blocks

namespace Fast

@[expose] public def fourth (p : ℕ) := decide (4 ∣ p ∧ ¬ 8 ∣ p)

@[expose] public def early (u : Seed) :=
  low 40 u || (decide (u.n ≤ 16) && run 40 u)

@[expose] public def later (u : Seed) :=
  decide (17 ≤ u.n) && run 8 u

public theorem early_sound : Sound (fun p ↦ p < 18) 40 early := by
  intro u t
  rcases Bool.or_eq_true_iff.mp t with l|r
  · obtain ⟨p,q⟩ := low_sound u l
    exact ⟨by omega,q⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq] at r
  exact ⟨by omega, (run_sound 40 u r.2).2⟩

public theorem later_sound : Sound (fun p ↦ 18 ≤ p) 8 later := by
  intro u t
  simp only [later,Bool.and_eq_true,decide_eq_true_eq] at t
  exact ⟨by omega, (run_sound 8 u t.2).2⟩

public theorem unite {s : ℕ → Bool} {a b c d : ℤ} {u v : ℕ}
    (l : Selected s (fun p ↦ p < 18) 40 a b u)
    (r : Selected s (fun p ↦ 18 ≤ p) 8 c d v) :
    ∃ S : Finset ↑components, (∀ U ∈ S, s (period U) = true) ∧
      2 * mass (u+v) ≤ ∑ U ∈ S, volume.real U.val := by
  obtain ⟨_,S,p,h⟩ := l
  obtain ⟨_,T,q,k⟩ := r
  have dis : Disjoint S T := Finset.disjoint_left.mpr fun U i j ↦
    (p U i).2.1.not_ge (q U j).2.1
  refine ⟨S ∪ T,?_,?_⟩
  · intro U e
    rcases Finset.mem_union.mp e with i|i
    · exact (p U i).1
    · exact (q U i).1
  rw [Finset.sum_union dis,show mass (u+v) = mass u + mass v by
    rw [mass,mass,mass,Nat.cast_add,add_div,add_mul],mul_add]
  exact add_le_add h k

end Fast

end Candidate.Grid.Blocks

end
end MandelbrotArea.Periods.RadialSum
