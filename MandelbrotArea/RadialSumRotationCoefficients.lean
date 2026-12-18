module

public import MandelbrotArea.RadialSumRotationInverse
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
# The full period rows including the main chart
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

open Real (circleAverage)

public lemma fourier {A : ℕ → ℂ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun i ↦ A i * z^i) (f z)) (k : ℕ) :
    A k = circleAverage (fun z ↦ f z * conj (z^k)) 0 1 := by
  have v (z : ℂ) (_ : ‖z‖ = 1) :
      HasSum (fun i : ℕ ↦ (if i = k then (1:ℂ) else 0) * z^i) (z^k) := by
    refine (hasSum_ite_eq k (z^k)).congr_fun fun i ↦ ?_
    by_cases e : i = k <;> simp [e]
  exact (hasSum_ite_eq k (A k)).unique ((cross h v).congr_fun (by
    intro i
    by_cases e : i = k <;> simp [e]))

public lemma identify {A : ℕ → ℂ} (h : AnalyticOnNhd ℂ f (closedBall 0 1))
    (u : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun i ↦ A i * z^i) (f z)) (k : ℕ) :
    coeff f k = A k :=
  (fourier (fun _ l ↦ analytic_series h l.le) k).trans (fourier u k).symm

public theorem main_coeff (j n : ℕ) :
    coeff (regular j 1) n = (2:ℂ)^(j+1) * ((n+j).choose j:ℂ) / 2^n := by
  refine identify (A:=fun k ↦ (2:ℂ)^(j+1) * ((k+j).choose j:ℂ) / 2^k)
    (regular_holomorphic j 1) ?_ n
  intro z h
  have t : ‖z/2‖ < 1 := by rw [norm_div,h]; norm_num
  have y := (hasSum_choose_mul_geometric_of_norm_lt_one j t).mul_left ((2:ℂ)^(j+1))
  rw [mul_one_div,← div_pow] at y
  rw [regular,ite_eq_left rfl]
  refine y.congr_fun fun k ↦ ?_
  rw [div_pow]
  ring

@[expose] public def fixedTerm (j n : ℕ) :=
  (2:ℂ)⁻¹^n * ((n+2*j+1).choose j:ℂ)

public theorem main_row (j k : ℕ) : row j 1 k = fixedTerm j k := by
  rw [row,shift,ite_eq_left rfl,main_coeff,fixedTerm,show k+(j+1)+j=k+2*j+1 by omega,
    pow_add (2:ℂ) k (j+1),inv_pow]
  field_simp

public theorem other_row (h : 1 < p) (j k : ℕ) : row j p k = LogMean.Common.row j p k := by
  rw [row,shift,ite_eq_right h.ne',add_zero,regular_coeff j k h]

@[expose] public def short (j r n : ℕ) := LogMean.Common.aggregate j r n + fixedTerm j n

public theorem split_row (j : ℕ) (t : 0 < p) (d : p ∣ n) :
    row j p (n/p) = ∑ r ∈ p.divisors, LogMean.mu (p/r) * short j r n := by
  by_cases u : p = 1
  · subst p
    simp [short,LogMean.Common.aggregate,LogMean.mu,main_row]
  have b : 1 < p := by omega
  have e : ∑ r ∈ p.divisors, LogMean.mu (p/r) = 0 := by
    rw [← Nat.sum_divisorsAntidiagonal' (fun i _ ↦ LogMean.mu i),
      Nat.sum_divisorsAntidiagonal (fun i _ ↦ LogMean.mu i),LogMean.mu_divisors,ite_eq_right u]
  simp only [short,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,e,zero_mul,add_zero]
  rw [other_row b,LogMean.Common.exact_rows j d b]

public lemma short_zero (d : q ∣ n) (t : 0 < n) (h : j+1 < q) : short j q n = 0 := by
  rw [short,LogMean.Common.aggregate,LogMean.Common.powers d t h,fixedTerm]
  ring

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
