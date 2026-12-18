module

public import MandelbrotArea.RadialSumRotationDifference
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
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Finite evaluation of each polynomially weighted geometric sum
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Rotation

open Susceptibility
open Lauricella (K)

variable {A : ℕ → ℂ} {D : ℕ}

@[expose] public def evaluate : ℕ → (ℕ → ℂ) → ℂ → ℂ
  | 0, A, z => A 0 * (1-z)⁻¹
  | d+1, A, z => (A 0 + z * evaluate d (delta A) z) * (1-z)⁻¹

public lemma telescope (h : ‖z‖ < 1)
    (s : HasSum (fun n ↦ delta A n * z^n) a) :
    HasSum (fun n ↦ A n * z^n) ((A 0 + z*a) * (1-z)⁻¹) := by
  have t := hasSum_geometric_of_norm_lt_one h
  have c := hasSum_sum_range_mul_of_summable_norm s.summable.norm t.summable.norm
  rw [s.tsum_eq,t.tsum_eq] at c
  have y : HasSum (fun n ↦ (A n-A 0)*z^n) (z*(a*(1-z)⁻¹)) := by
    apply (hasSum_nat_add_iff' 1).mp
    rw [Finset.sum_range_one,sub_self,zero_mul,sub_zero]
    refine (c.mul_left z).congr_fun fun n ↦ ?_
    rw [← Finset.sum_range_sub A,pow_succ,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i e ↦ ?_
    rw [mul_assoc (delta A i),← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp e))]
    rw [delta]
    ring
  rw [add_mul,mul_assoc z]
  exact ((t.mul_left (A 0)).add y).congr_fun fun i ↦ by ring

public theorem finite_sum (h : Degree D A) (b : ‖z‖ < 1) :
    HasSum (fun n ↦ A n * z^n) (evaluate D A z) := by
  induction D generalizing A with
  | zero =>
    rw [Degree] at h
    exact ((hasSum_geometric_of_norm_lt_one b).mul_left (A 0)).congr_fun fun n ↦ by rw [h n]
  | succ d ih => exact telescope b (ih h)

public lemma determined {B : ℕ → ℂ} (e : ∀ i ≤ D, A i = B i) (z : ℂ) :
    evaluate D A z = evaluate D B z := by
  induction D generalizing A B with
  | zero => simp [evaluate,e _ le_rfl]
  | succ d ih =>
    have l (i : ℕ) (a : i ≤ d) : delta A i = delta B i := by
      rw [delta,delta,e i (by omega),e (i+1) (by omega)]
    rw [evaluate,evaluate,ih l,e 0 (Nat.zero_le _)]

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
