module

public import MandelbrotArea.RadialSumChebyshevRotations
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
# Rational velocity sums at every frequency and every root average
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Chebyshev

open Susceptibility
open Lauricella (K)

public lemma fourth_lt (u : 0 < q) : ‖fourth q‖ < 1 := by
  rw [fourth,norm_pow,norm_inv]
  exact pow_lt_one₀ (by positivity) (by norm_num) u.ne'

public lemma second_lt (u : 0 < q) : ‖second q‖ < 1 := by
  rw [second,norm_pow,norm_inv]
  exact pow_lt_one₀ (by positivity) (by norm_num) u.ne'

public lemma extra_lt (u : 0 < q) : ‖extra q‖ < 1 := by
  rw [extra]
  split_ifs with h
  · obtain ⟨j,rfl⟩ := h
    have v : 2 ≤ j+j := by omega
    rw [second,norm_mul,norm_pow,norm_inv]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (by positivity) (by norm_num) v) (norm_nonneg _)) (by norm_num)
  simp

@[expose] public def fraction (a : ℂ) := a/(1-a)
@[expose] public def model (q : ℕ) (z : ℂ) :=
  fraction (fourth q * z^q) - fraction (second q * z^q) + fraction (extra q * z^q)

public lemma fraction_sum (h : ‖a‖ < 1) (l : ‖z‖ ≤ 1) (q : ℕ) :
    HasSum (fun n : ℕ ↦ (a * z^q)^(n+1)) (fraction (a*z^q)) := by
  have t : ‖a*z^q‖ < 1 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) l)).trans_lt h
  rw [fraction,div_eq_mul_inv]
  exact ((hasSum_geometric_of_norm_lt_one t).mul_left _).congr_fun fun n ↦ pow_succ' _ n

public lemma model_sum (u : 0 < q) (l : ‖z‖ ≤ 1) :
    HasSum (fun n ↦ powerTrace (n+1) q (-2) * z^(q*(n+1))) (model q z) := by
  have a := (fraction_sum (fourth_lt u) l q).sub (fraction_sum (second_lt u) l q)
  refine (a.add (fraction_sum (extra_lt u) l q)).congr_fun fun n ↦ ?_
  rw [power (Nat.succ_pos n),pow_mul]
  simp only [mul_pow,Nat.succ_eq_add_one]
  ring

public theorem rates (u : 0 < q) (l : ‖z‖ ≤ 1) :
    HasSum (fun p ↦ rate p q (-2) (z^p)) (model q z) := by
  have y := rotation_series fast_tip u l
  exact y.1.hasSum_iff.mpr (y.2.unique (model_sum u l))

public theorem endpoint (u : 0 < q) :
    HasSum (fun p ↦ rate p q (-2) 1)
      (fraction (fourth q) - fraction (second q) + fraction (extra q)) := by
  simpa only [model,one_pow,mul_one] using rates u (show ‖(1:ℂ)‖ ≤ 1 by simp)

public theorem first_endpoint :
    HasSum (fun p ↦ ↑p * Exterior.block p (-2) 1) (-2/3:ℂ) := by
  have h := endpoint (by decide : 0 < 1)
  norm_num [rate,turn,fraction,fourth,second,extra] at h
  convert h using 1
  norm_num

end TracePair.Chebyshev

end
end MandelbrotArea.Periods.RadialSum
