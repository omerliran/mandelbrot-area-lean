module

public import MandelbrotArea.RadialSumExteriorParseval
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
# Power traces of the rescaled inverse multiplier at infinity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Product

open Susceptibility
open Lauricella (K)

open scoped Classical
open Moving (term)

@[expose] public def scaled (p q d j : ℕ) (z : ℂ) :=
  ∑ k ∈ Finset.range (2*q*j+1), (term p (p*q*j) k:ℂ) * z^(2*d*j-k)

public lemma analytic (p q d j : ℕ) (z : ℂ) :
    AnalyticAt ℂ (scaled p q d j) z :=
  Finset.analyticAt_fun_sum _ fun _ _ ↦ analyticAt_const.mul (analyticAt_id.pow _)

public theorem scaled_eq (t : 0 < p) (l : q ≤ d) (h : 1 ≤ ‖z‖) (j : ℕ) :
    scaled p q d j z =
      ∑ u : Node p, (z^(2*d) * extended u.val z⁻¹ ^ (p*q)) ^ j := by
  have a : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h
  have b : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le h)
  calc
    _ = z^(2*d*j) * Moving.power p (p*q*j) z⁻¹ := by
      have e : 2*(p*q*j)/p = 2*q*j := by
        rw [show 2*(p*q*j) = p*(2*q*j) by ring,Nat.mul_div_cancel_left _ t]
      rw [scaled,Moving.power,e,Finset.mul_sum]
      refine Finset.sum_congr rfl fun k s ↦ ?_
      have v : k ≤ 2*q*j := Nat.le_of_lt_succ (Finset.mem_range.mp s)
      rw [pow_sub₀ _ b (v.trans (by gcongr)),inv_pow]
      ring
    _ = _ := by
      rw [Moving.power_eq t _ a,Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [mul_pow,pow_mul,pow_mul _ (p*q) j]

public lemma start (p q d : ℕ) : scaled p q d 0 0 = (Fintype.card (Node p):ℂ) := by
  simp [scaled,Moving.term_eq,Reversion.zero]

public lemma lower (p : ℕ) (l : q < d) (v : 0 < j) : scaled p q d j 0 = 0 := by
  apply Finset.sum_eq_zero
  intro k e
  have a : k ≤ 2*q*j := Nat.le_of_lt_succ (Finset.mem_range.mp e)
  have h : 2*q*j < 2*d*j := Nat.mul_lt_mul_of_pos_right (by omega) v
  rw [zero_pow (by omega : 2*d*j-k ≠ 0),mul_zero]

public lemma leading (t : 0 < p) (u : 0 < q) (v : 0 < j) :
    scaled p q q j 0 =
      (Fintype.card (Node p):ℂ) * ((-4:ℂ)⁻¹ ^ (p*q))^j := by
  rw [scaled,Finset.sum_range_succ,Finset.sum_eq_zero]
  · rw [zero_add,Nat.sub_self,pow_zero,mul_one,Moving.term_trace,mul_assoc 2,mul_assoc p,
      Means.midpoint t (Nat.mul_pos u v),Arithmetic.count_eq,← pow_mul,mul_assoc]
  intro k e
  have h := Finset.mem_range.mp e
  rw [zero_pow (Nat.sub_pos_of_lt h).ne',mul_zero]

@[expose] public def top (p q d : ℕ) := if q = d then (-4:ℂ)⁻¹^(p*q) else 0

public theorem at_zero (t : 0 < p) (u : 0 < q) (l : q ≤ d) (j : ℕ) :
    scaled p q d j 0 = ∑ _u : Node p, (top p q d)^j := by
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rcases j with _|j
  · rw [start,pow_zero,mul_one]
  rw [top]
  rcases l.eq_or_lt with rfl|e
  · rw [ite_eq_left rfl,leading t u (Nat.succ_pos j)]
  rw [ite_eq_right e.ne,lower p e (Nat.succ_pos j),zero_pow (Nat.succ_ne_zero j),mul_zero]

end TracePair.Product

end
end MandelbrotArea.Periods.RadialSum
