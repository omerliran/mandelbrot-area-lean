module

public import MandelbrotArea.RadialSumChebyshevProduct
public import MandelbrotArea.RadialSumChebyshevAngular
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
# Summing the logarithm over all exact periods at the tip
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

open LogMean.Post (logLine)

public theorem logarithm_series (h : Fast c) (u : 0 < q) (l : ‖z‖ ≤ 1) :
    Summable (fun p ↦ grouped p q c (z^p)) ∧
    HasSum (fun n : ℕ ↦ -powerTrace (n+1) q c * z^(q*(n+1)) / (n+1:ℂ))
      (∑' p, grouped p q c (z^p)) := by
  have y : Summable (uncurry (logEntry c z q)) := by
    refine Summable.of_norm_bounded (absolute h u).norm fun i ↦ ?_
    change ‖logEntry c z q i.1 i.2‖ ≤ ‖cell c q i.1 i.2‖
    rw [logEntry,norm_div,norm_mul,norm_neg,norm_pow,Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos i.1 with b|b
    · rw [b,Nat.cast_zero,div_zero]; exact norm_nonneg _
    exact div_le_self (by positivity) (by exact_mod_cast b) |>.trans
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) l))
  have r (n : ℕ) := ((cell_sum c q n).neg.mul_right (z^(q*n))).div_const (n:ℂ)
  have a := y.hasSum.prod_fiberwise r
  have d := y.prod_symm.hasSum.prod_fiberwise (fun p ↦ grouped_period h.repelling u l p)
  have b : ∑' p, grouped p q c (z^p) = ∑' i, uncurry (logEntry c z q) i :=
    d.tsum_eq.trans (Equiv.tsum_eq (Equiv.prodComm _ _) _)
  refine ⟨d.summable,?_⟩
  rw [b]
  simpa only [Finset.sum_range_one,Nat.cast_zero,div_zero,sub_zero,
    ite_eq_right (Nat.succ_ne_zero _),Nat.cast_add,Nat.cast_one] using (hasSum_nat_add_iff' 1).mpr a

@[expose] public def signed (q : ℕ) (z : ℂ) :=
  logLine (fourth q) (z^q) - logLine (second q) (z^q) + logLine (extra q) (z^q)

public theorem signed_sum (u : 0 < q) (l : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ -powerTrace (n+1) q (-2) * z^(q*(n+1)) / (n+1:ℂ))
      (signed q z) := by
  have e : ‖z^q‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) l
  have a := (line_sum (fourth_lt u) e).sub (line_sum (second_lt u) e)
  refine (a.add (line_sum (extra_lt u) e)).congr_fun fun n ↦ ?_
  rw [power (Nat.succ_pos n),pow_mul]
  simp only [mul_pow,Nat.succ_eq_add_one]
  ring

public theorem sum_logs (u : 0 < q) (l : ‖z‖ ≤ 1) :
    HasSum (fun p ↦ grouped p q (-2) (z^p)) (signed q z) := by
  have y := logarithm_series fast_tip u l
  exact y.1.hasSum_iff.mpr (y.2.unique (signed_sum u l))

@[expose] public def rational (q : ℕ) (z : ℂ) :=
  (1-fourth q * z^q)*(1-extra q * z^q)/(1-second q * z^q)

public lemma exp_signed (u : 0 < q) (l : ‖z‖ ≤ 1) :
    Complex.exp (signed q z) = rational q z := by
  have e : ‖z^q‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) l
  have d (a : ℂ) (b : ‖a‖ < 1) : Complex.exp (logLine a (z^q)) = 1-a*z^q :=
    Complex.exp_log (Complex.slitPlane_ne_zero (slit b e))
  rw [signed,Complex.exp_add,Complex.exp_sub,d _ (fourth_lt u),d _ (second_lt u),
    d _ (extra_lt u),rational,div_mul_eq_mul_div]

end TracePair.Chebyshev

end
end MandelbrotArea.Periods.RadialSum
