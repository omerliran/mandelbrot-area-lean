module

public import MandelbrotArea.RadialSumProjectWindow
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
# Only the initial samples of the correlation are needed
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
open scoped Classical

public theorem reduce (n : ℕ) (P : ℂ[X]) :
    evaluate (P %ₘ minimal n) (allPairs n) = evaluate P (allPairs n) := by
  rw [evaluate_eq,evaluate_eq]
  have h : recurs (allPairs n) (minimal n * (P /ₘ minimal n)) :=
    (recurrence n).multiple (dvd_mul_right _ _)
  conv_rhs => rw [← modByMonic_add_div P (minimal n),map_add,LinearMap.add_apply,h,add_zero]

@[expose] public def test (n : ℕ) (P : ℂ[X]) :=
  (∑ z ∈ realZeros P, C (weightAt P z:ℂ) * filterAt n P z) %ₘ P

public lemma short (n : ℕ) :
    (test n (minimal n)).natDegree < (minimal n).natDegree :=
  natDegree_modByMonic_lt _ (monic n) (nontrivial n)

public theorem compact (n : ℕ) :
    (evaluate (test n (minimal n)) (allPairs n)).re = row n := by
  rw [test,reduce,← recover_row,recover,evaluate_eq,map_sum,LinearMap.sum_apply,
    Finset.sum_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [map_mul,aeval_C,Module.End.mul_apply,Module.algebraMap_end_apply,
    Pi.smul_apply,smul_eq_mul,evaluate_eq,Complex.mul_re]
  simp

public theorem from_prefix {s : ListSpace} {P : ℂ[X]} (t : (minimal n).natDegree ≤ m)
    (h : ∀ i < 2*m, s i = allPairs n i) (e : least s m P) :
    (evaluate (test n P) s).re = row n := by
  have w (Q : ℂ[X]) : solution s m Q ↔ solution (allPairs n) m Q := by
    rw [solution,solution,and_congr_right_iff]
    intro _
    rw [and_congr_right_iff]
    intro d
    refine forall_congr' fun j ↦ imp_congr_right fun l ↦ ?_
    suffices eqn Q s j = eqn Q (allPairs n) j by rw [this]
    exact Finset.sum_congr rfl fun i k ↦ by
      rw [Finset.mem_range] at k
      rw [h _ (by omega)]
  have v := (least_iff t P).mp ⟨(w P).mp e.1,fun Q d ↦ e.2 Q ((w Q).mpr d)⟩
  rw [v,← compact n]
  congr 1
  apply Finset.sum_congr rfl
  intro i k
  have b := short n
  rw [Finset.mem_range] at k
  rw [h _ (by omega)]

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
