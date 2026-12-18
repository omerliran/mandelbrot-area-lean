module

public import MandelbrotArea.RadialSumLogCommonPairBasis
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
# Rational pairings of the complete period traces at arbitrary angular orders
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

open Polynomial Post.Laurent

@[expose] public def pair (j i q d : ℕ) (P : ℚ[X]) (m : ℕ) :=
  ((P.eval (m:ℚ):ℚ):ℂ) * aggregate j m (q*m) * conj (aggregate i m (d*m))

@[expose] public def expression (j i q d : ℕ) (P : ℚ[X]) :=
  P * binomial j q * binomial i d

@[expose] public def ratio (q d : ℕ) := (2:ℂ)⁻¹^(q+d)

@[expose] public def geometric (j i q d : ℕ) (P : ℚ[X]) (m : ℕ) :=
  (((expression j i q d P).eval (m:ℚ):ℚ):ℂ) * ratio q d ^ m

@[expose] public def energy (j i q d : ℕ) (P : ℚ[X]) :=
  evaluate (expression j i q d P) (ratio q d) +
    ∑ m ∈ Finset.range (max j i + 2), (pair j i q d P m - geometric j i q d P m)

public theorem stabilized (s : 0 < q) (t : 0 < d) (y : max j i + 2 ≤ m) (P : ℚ[X]) :
    pair j i q d P m = geometric j i q d P m := by
  rw [pair,aggregate_conj,aggregate,aggregate,powers (dvd_mul_left m q) (Nat.mul_pos s
    (by omega)) (by omega),powers (dvd_mul_left m d) (Nat.mul_pos t (by omega)) (by omega),
    geometric,expression,eval_mul,eval_mul,polynomial_binomial,polynomial_binomial,ratio,
    ← pow_mul,add_mul,pow_add]
  push_cast
  ring

public theorem energy_sum (j i : ℕ) (s : 0 < q) (t : 0 < d) (P : ℚ[X]) :
    HasSum (pair j i q d P) (energy j i q d P) := by
  have r : ‖ratio q d‖ < 1 := by
    rw [ratio,norm_pow,norm_inv,Complex.norm_ofNat]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have a : HasSum (geometric j i q d P) (evaluate (expression j i q d P) (ratio q d)) :=
    summation _ r
  have y := hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional _)
    (s:=Finset.range (max j i + 2))
    (f:=fun m ↦ pair j i q d P m - geometric j i q d P m)
    fun m b ↦ sub_eq_zero.mpr (stabilized s t (Nat.not_lt.mp (mt Finset.mem_range.mpr b)) P)
  exact (a.add y).congr_fun fun _ ↦ by ring

public theorem energy_rational (j i q d : ℕ) (P : ℚ[X]) : energy j i q d P ∈ Q := by
  have t : ratio q d ∈ Q := Q.pow_mem (Q.inv_mem q_two) _
  apply Q.add_mem (eval_rational _ t)
  refine Q.sum_mem fun m _ ↦ Q.sub_mem ?_ ?_
  · rw [pair,aggregate_conj]
    exact Q.mul_mem (Q.mul_mem (q_iff.mpr ⟨_,rfl⟩) (filtered_rational _ _ _))
      (filtered_rational _ _ _)
  exact Q.mul_mem (q_iff.mpr ⟨_,rfl⟩) (Q.pow_mem t _)

public theorem dirichlet (j : ℕ) (h : 0 < q) :
    ∃ r : ℚ, HasSum (fun m : ℕ ↦ (↑(q*m):ℝ) * ‖aggregate j m (q*m)‖^2) (r:ℝ) := by
  obtain ⟨r,t⟩ := q_iff.mp (energy_rational j j q q (C (q:ℚ) * X))
  refine ⟨r,Complex.hasSum_ofReal.mp ?_⟩
  rw [Complex.ofReal_ratCast,t]
  refine (energy_sum j j h h (C (q:ℚ) * X)).congr_fun fun m ↦ ?_
  rw [pair,eval_mul,eval_C,eval_X,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast
  rfl

public theorem reciprocal_dirichlet (h : 0 < q) :
    HasSum (fun m : ℕ ↦ (↑(q*m):ℝ) * ‖aggregate 0 m (q*m)‖^2)
      (q * ((1/4:ℝ)^q / (1-(1/4:ℝ)^q)^2 - (1/4:ℝ)^q)) := by
  have y := hasSum_coe_mul_geometric_of_norm_lt_one (r:=(1/4:ℝ)^q)
    (by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_lt_one₀ (by norm_num) (by norm_num) h.ne')
  refine ((y.sub (hasSum_ite_eq 1 ((1/4:ℝ)^q))).mul_left (q:ℝ)).congr_fun fun m ↦ ?_
  rcases lt_trichotomy m 1 with a|rfl|a
  · simp [show m = 0 by omega]
  · simp [aggregate]
  rw [aggregate,powers (dvd_mul_left _ _) (Nat.mul_pos h (by omega)) a,Nat.choose_zero_right,
    Nat.cast_one,mul_one,norm_neg,norm_pow,norm_inv,Complex.norm_ofNat,Nat.cast_mul,
    ite_eq_right a.ne',sub_zero,← pow_mul (1/4:ℝ)]
  rw [pow_right_comm,show ((2:ℝ)⁻¹)^2=1/4 by norm_num,mul_assoc]

public theorem reciprocal_norm :
    HasSum (fun m : ℕ ↦ (m:ℝ) * ‖aggregate 0 m m‖^2) (7/36:ℝ) := by
  have h := reciprocal_dirichlet one_pos
  norm_num at h
  exact h

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
