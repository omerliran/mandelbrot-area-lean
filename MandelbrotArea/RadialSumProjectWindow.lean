module

public import MandelbrotArea.RadialSumProjectLength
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
# A finite set of equations identifying the minimal recurrence
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Project

open Susceptibility
open Lauricella (K)

open Polynomial
variable {P : ℂ[X]} {s : ListSpace}

@[expose] public def eqn (P : ℂ[X]) (s : ListSpace) (j : ℕ) :=
  ∑ i ∈ Finset.range (P.natDegree+1), P.coeff i * s (j+i)

public theorem eqn_eq (P : ℂ[X]) (s : ListSpace) (j : ℕ) :
    eqn P s j = aeval shift P s j := by
  conv_rhs => rw [as_sum_range_C_mul_X_pow P,map_sum,LinearMap.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul,aeval_C,map_pow,aeval_X,Module.End.mul_apply,
    Module.algebraMap_end_apply,Pi.smul_apply,smul_eq_mul,shift_power]

public theorem determined (h : recurs s P) (e : P.Monic)
    (u : ∀ i < P.natDegree, s i = 0) : s = 0 := by
  funext j
  change s j = 0
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases lt_or_ge j P.natDegree with l|l
    · exact u j l
    let k := j-P.natDegree
    have v : k + P.natDegree = j := Nat.sub_add_cancel l
    have w := congrFun h k
    rw [← eqn_eq,eqn,Finset.sum_range_succ,e.coeff_natDegree,one_mul,v,
      Finset.sum_eq_zero,zero_add,Pi.zero_apply] at w
    · exact w
    intro i t
    rw [Finset.mem_range] at t
    rw [ih _ (show k+i < j by omega),mul_zero]

public theorem sample_iff (t : (minimal n).natDegree ≤ m) (P : ℂ[X]) :
    (∀ j < m, eqn P (allPairs n) j = 0) ↔ minimal n ∣ P := by
  rw [← minimal_iff]
  constructor
  · intro h
    apply determined ((recurrence n).substitute P) (monic n)
    intro i d
    rw [← eqn_eq]
    exact h _ (d.trans_le t)
  intro h i _
  rw [eqn_eq,h]
  rfl

@[expose] public def solution (s : ListSpace) (m : ℕ) (P : ℂ[X]) : Prop :=
  P.Monic ∧ P.natDegree ≤ m ∧ ∀ j < m, eqn P s j = 0

@[expose] public def least (s : ListSpace) (m : ℕ) (P : ℂ[X]) : Prop :=
  solution s m P ∧ ∀ Q, solution s m Q → P.natDegree ≤ Q.natDegree

public theorem least_iff (t : (minimal n).natDegree ≤ m) (P : ℂ[X]) :
    least (allPairs n) m P ↔ P = minimal n := by
  have u : solution (allPairs n) m (minimal n) :=
    ⟨monic n,t,(sample_iff t _).mpr dvd_rfl⟩
  constructor
  · intro h
    exact eq_of_monic_of_dvd_of_natDegree_le (monic n) h.1.1 ((sample_iff t _).mp h.1.2.2)
      (h.2 _ u)
  rintro rfl
  exact ⟨u,fun _ h ↦ natDegree_le_of_dvd ((sample_iff t _).mp h.2.2) h.1.ne_zero⟩

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
