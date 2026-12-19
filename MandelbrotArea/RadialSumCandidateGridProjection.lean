module

public import MandelbrotArea.RadialSumCandidateGridFastPackets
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
# Period projections of verified area packets
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid.Blocks

variable {select : ℕ → Bool} {h t u : ℕ} {X Y Z : ℤ} {P : ℕ → Prop}
  {F : Seed → Bool} {us : List Seed}

@[expose] public def order (k p : ℕ) : Bool :=
  decide (2^k ∣ p ∧ ¬ 2^(k+1) ∣ p)

/-- Retain just the required periods, preserving the horizontal separation.
All expensive orbit checks come from the previously verified packet. -/
public theorem keep (s : ℕ → Bool) (k : testFor select h F X Y us = true) (l : Z ≤ X) :
    testFor s h F Z Y (us.filter fun v ↦ s (v.n+1)) = true := by
  induction us generalizing X Z with
  | nil =>
    simp only [testFor,decide_eq_true_eq] at k
    simpa only [List.filter_nil,testFor,decide_eq_true_eq] using l.trans k
  | cons v vs ih =>
    simp only [testFor,Bool.and_eq_true,decide_eq_true_eq] at k
    have p := k.1.1.1.1
    have a : 0 ≤ (margin h:ℤ) := by positivity
    by_cases m : s (v.n+1) = true
    · simp only [List.filter_cons,m,ite_true,testFor,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨⟨⟨by omega,k.1.1.1.2⟩,trivial⟩,k.1.2⟩,ih k.2 le_rfl⟩
    simp only [List.filter_cons,ite_eq_right m]
    exact ih k.2 (by omega)

public theorem project (s : ℕ → Bool) (q : Sound P h F)
    (k : testFor select h F X Y us = true ∧ total us = t)
    (e : total (us.filter fun v ↦ s (v.n+1)) = u) :
    Selected s P h X Y u :=
  selected q ⟨keep s k.1 le_rfl,e⟩

public theorem skip_packet (s : ℕ → Bool) (l : Selected select P h X Y t) :
    Selected s P h X Y 0 := ⟨l.1,∅,by simp,by simp [mass]⟩


public theorem project_one (s : ℕ → Bool) (q : Sound P h F)
    (_l : Selected select P h X Y t) {v : Seed}
    (a : (F v = true ∧ s (v.n+1) = true ∧ X + margin h < v.c.x ∧ 2*t = v.t) ∧
      Y = v.c.x+margin h) : Selected s P h X Y t := by
  rw [a.2]
  exact single q a.1

end Candidate.Grid.Blocks

end
end MandelbrotArea.Periods.RadialSum
