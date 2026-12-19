module

public import MandelbrotArea.RadialSumCandidateFourEquation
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
import Mathlib.Tactic.ComputeDegree
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Counting all possible parameters at each multiplier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Four

open Polynomial

@[expose] public def sextic (z : ℂ) : ℂ[X] :=
  X^6+3*X^5+3*X^4+3*X^3+2*X^2+1 +
    C (z/16)*(X^4+X^3-X^2-3) + C (z^2/256)*(3-X^2) - C (z^3/4096)

public theorem eval_sextic (c z : ℂ) : (sextic z).eval c = eqn c z := by
  simp [sextic,eqn]
  ring

public theorem degree_sextic (z : ℂ) : (sextic z).natDegree = 6 := by
  unfold sextic
  compute_degree!

public theorem exhaust {f : Fin 6 → ℂ} (hi : Injective f)
    (h : ∀ i, eqn (f i) z = 0) (hc : eqn c z = 0) : ∃ i, f i = c := by
  classical
  have hn : sextic z ≠ 0 := by
    intro e
    have a := degree_sextic z
    rw [e,natDegree_zero] at a
    contradiction
  have iff (b : ℂ) : b ∈ (sextic z).roots.toFinset ↔ eqn b z = 0 := by
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot,eval_sextic]
  have r : Finset.univ.image f = (sextic z).roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
      exact (iff _).2 (h i)
    · rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq (degree_sextic _))
  have a := (iff c).2 hc
  simpa [← r] using a

end Candidate.Four

end
end MandelbrotArea.Periods.RadialSum
