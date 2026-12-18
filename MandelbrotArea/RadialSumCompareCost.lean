module

public import MandelbrotArea.RadialSumCompareShort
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
# Exponential suppression of products with a nonleading trace
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Compare

open Susceptibility Rotation Forward Transfer Deform Disk
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

@[expose] public def cost (q r : ℕ) :=
  (↑(q+r):ℝ)^5 * (Band.A q r * Band.D q r) * discount (q+r) q

public lemma cost_nonneg (q r : ℕ) : 0 ≤ cost q r := by
  have := Band.A_pos q r
  have := Band.D_pos q r
  have := discount_pos (q+r) q
  unfold cost
  positivity

public lemma product_bound (t : Frame q r) :
    size q r * gaussian (q+r) q * (15*(↑(q+r):ℝ)^2*4^(q+r)) ≤ 270*cost q r := by
  have h := high_discount t.large r
  have := positive_main q r
  have := gaussian_pos (q+r) q
  have a := mul_le_mul (size_bound t) h (by positivity) (by positivity)
  rw [cost,← main_fixed]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right a (by positivity :
    0 ≤ 15*(↑(q+r):ℝ)^2)).trans_eq ?_) <;> ring

public lemma square_bound (t : Frame q r) : size q r ^ 2 ≤ 36 * cost q r := by
  have e := main_square t.pos r
  have y : (1:ℝ) ≤ ↑(q+r) := by exact_mod_cast t.total
  have h := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ 4*(↑(q+r):ℝ)^4)
  refine (pow_le_pow_left₀ (size_nonneg _ _) (size_bound t) 2).trans ?_
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · ring
  refine le_trans ?_ (le_of_eq (show
    9 * (Band.A q r*Band.D q r)*discount (q+r) q*(4*(↑(q+r):ℝ)^5) =
      36*cost q r by rw [cost];ring))
  have := discount_pos (q+r) q
  have := Band.A_pos q r
  have := Band.D_pos q r
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ y (by decide : 4 ≤ 5)) (by positivity)) (by positivity)

public lemma channel_high (t : Frame q r) (e : p ∈ n.divisors) (b : q ∣ p) (h : q < n*k) :
    ‖Forward.channel (q+r-1) n k p‖ ≤ size q r * gaussian (q+r) q := by
  rw [Forward.channel,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Common.mu_le _)).trans
    (short_bound t b (dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors e) k) h)

public lemma channel_any (t : Frame q r) (e : p ∈ n.divisors) (u : 0 < k) :
    ‖Forward.channel (q+r-1) n k p‖ ≤ 15*(↑(q+r):ℝ)^2*4^(q+r) := by
  simpa only [Nat.sub_add_cancel t.total] using Disk.channel_bound (q+r-1) e u

public lemma link_bound (t : Frame q r) (y : q ∣ n) (u : 0 < k) (h : q < n*k)
    (a : p ∈ n.divisors) (b : s ∈ n.divisors) :
    ‖if n ∣ p*s then Forward.channel (q+r-1) n k p *
      conj (Forward.channel (q+r-1) n k s) else 0‖ ≤ 270*cost q r := by
  split
  next i =>
    rw [norm_mul,Complex.norm_conj]
    rcases t.prime.dvd_mul.mp (y.trans i) with z|z
    · exact (mul_le_mul (channel_high t a z h) (channel_any t b u) (norm_nonneg _)
        (mul_nonneg (size_nonneg _ _) (gaussian_pos _ _).le)).trans (product_bound t)
    rw [mul_comm]
    exact (mul_le_mul (channel_high t b z h) (channel_any t a u) (norm_nonneg _)
      (mul_nonneg (size_nonneg _ _) (gaussian_pos _ _).le)).trans (product_bound t)
  rw [norm_zero]
  exact mul_nonneg (by norm_num) (cost_nonneg _ _)

public theorem combined_high (t : Frame q r) (y : q ∣ n) (u : 0 < k) (h : q < n*k) :
    ‖Rotation.combined (q+r-1) n k‖ ≤ (n:ℝ)^2 * (270*cost q r) := by
  rw [autocorrelation]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ e ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun _ b ↦ link_bound t y u h e b))).trans ?_
  rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,←mul_assoc,←sq]
  have v : (↑n.divisors.card:ℝ) ≤ n := Nat.cast_le.mpr (Nat.card_divisors_le_self _)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) v 2)
    (mul_nonneg (by norm_num) (cost_nonneg _ _))

end TracePair.Compare

end
end MandelbrotArea.Periods.RadialSum
