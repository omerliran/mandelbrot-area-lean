module

public import MandelbrotArea.RadialSumRotationTaylor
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
# Polynomial dependence of the full period rows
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

open LogMean.Gap

public theorem aggregate_degree (j : ℕ) (t : 0 < n) :
    Degree j (fun k ↦ (2:ℂ)^(n*(k+1)) * LogMean.Common.aggregate j n (n*(k+1))) := by
  obtain ⟨M⟩ := has_motion t
  have v (z : ℂ) (e : z ∈ phases n) := scaled_powers (n:=n) (M.reciprocal_analytic z e)
    (by rw [Motion.reciprocal,M.initial z e,(phase_point M.pos e).2]) j
  refine ((Degree.sum _ v).sub (v 1 (one_phase _ t))).congr fun k ↦ ?_
  obtain ⟨m,y⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos t (Nat.succ_pos k)).ne'
  have e : n ∣ m+1 := ⟨k+1,y.symm⟩
  have u := coeff_congr (LogMean.Common.together M y) (j+1)
  rw [coeff_add ((M.reciprocal_analytic 1 (one_phase _ t)).fun_pow _)
    (LogMean.Common.filtered_analytic e)] at u
  unfold LogMean.Common.total at u
  rw [LogMean.Post.Laurent.sum_coeff _ (fun z c ↦ M.reciprocal z c ^ (k+1))
      (fun z h ↦ (M.reciprocal_analytic z h).fun_pow _)] at u
  rw [y,LogMean.Common.aggregate_eq e,eq_sub_of_add_eq' u.symm]
  simp only [Nat.cast_succ,← Finset.mul_sum,← Finset.sum_div]
  ring

public theorem short_degree (j : ℕ) (t : 0 < n) :
    Degree j (fun k ↦ (2:ℂ)^(n*(k+1)) * short j n (n*(k+1))) := by
  have y := (((Degree.choose j).translate (j+1)).dilate n).translate 1
  refine ((aggregate_degree j t).add y).congr fun i ↦ ?_
  rw [short,mul_add,fixedTerm,← mul_assoc _ ((2:ℂ)⁻¹^_),inv_pow,
    mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)),one_mul,
    show n*(i+1)+(j+1)+j=n*(i+1)+2*j+1 by omega]

public lemma short_progression (j : ℕ) (t : 0 < n) (v : 0 < q) :
    Degree j (fun k ↦ (2:ℂ)^(n*q*(k+1)) * short j n (n*q*(k+1))) := by
  have a := ((short_degree j t).translate (q-1)).dilate q
  exact a.congr fun i ↦ by
    rw [mul_assoc n q,show q*i+(q-1)+1=q*(i+1) by rw [mul_add,mul_one]; omega]

public theorem row_degree (j : ℕ) (t : 0 < p) (u : 0 < d) :
    Degree j (fun k ↦ (2:ℂ)^(p*d*(k+1)) * row j p (d*(k+1))) := by
  have y (n : ℕ) (e : n ∈ p.divisors) :=
    (short_progression j (divisor_pos e)
      (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd t (Nat.dvd_of_mem_divisors e)) (divisor_pos e)) u)).scale
        (LogMean.mu (p/n))
  refine (Degree.sum _ y).congr fun k ↦ ?_
  have v := split_row j t (dvd_mul_right p (d*(k+1)))
  rw [Nat.mul_div_cancel_left _ t,← mul_assoc p d] at v
  rw [v,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n e ↦ ?_
  rw [← mul_assoc n,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors e),mul_left_comm]

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
