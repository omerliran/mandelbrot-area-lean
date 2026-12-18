module

public import MandelbrotArea.RadialSumDiskCentral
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
# All reciprocal autocorrelations have geometric base sixteen
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Disk

open Susceptibility Rotation Forward Transfer Deform
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

public lemma channel_bound (j : ℕ) (e : p ∈ n.divisors) (v : 0 < k) :
    ‖Forward.channel j n k p‖ ≤ 15*(↑(j+1):ℝ)^2*4^(j+1) := by
  have h := Nat.mul_pos (Nat.pos_of_ne_zero (Nat.mem_divisors.mp e).2) v
  have d := dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors e) k
  rw [Forward.channel,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Common.mu_le _)).trans (short_universal j d h)

public theorem combined_bound (j n : ℕ) (v : 0 < k) :
    ‖Rotation.combined j n k‖ ≤ (n:ℝ)^2 * (225*(↑(j+1):ℝ)^4 * 16^(j+1)) := by
  let L := 15*(↑(j+1):ℝ)^2*4^(j+1)
  have y (r s : ℕ) (e : r ∈ n.divisors) (h : s ∈ n.divisors) :
      ‖if n ∣ r*s then Forward.channel j n k r * conj (Forward.channel j n k s) else 0‖ ≤ L^2 := by
    split
    · rw [norm_mul,Complex.norm_conj,sq]
      exact mul_le_mul (channel_bound j e v) (channel_bound j h v) (norm_nonneg _) (by positivity)
    rw [norm_zero]
    positivity
  rw [autocorrelation]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r e ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun s h ↦ y r s e h))).trans ?_
  rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,←mul_assoc,←sq]
  have u : (↑n.divisors.card:ℝ) ≤ n := Nat.cast_le.mpr (Nat.card_divisors_le_self _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) u 2) (sq_nonneg L)).trans_eq ?_
  rw [show (16:ℝ)=4^2 by norm_num,pow_right_comm (4:ℝ)]
  unfold L
  ring

@[expose] public def cost (j n : ℕ) := π * ((n:ℝ)^2 * (225*(↑(j+1):ℝ)^4 * 16^(j+1)))

public theorem interior_bound (j : ℕ) (t : q.Prime) (e : 0 < d) :
    ‖Deform.moment (q*d) (inverseMoment j) (Deform.radius q) 1 -
       Deform.boundary j (q*d) (scaleAt q)‖ ≤ 2 * cost j (q*d) := by
  have a := group_sum j (q*d) (radius_inside t.pos) norm_one
  have b := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_right (cost j (q*d))
  rw [scaleAt,←a.tsum_eq]
  refine (norm_tsum_le_tsum_norm a.summable.norm).trans
    ((a.summable.norm.tsum_le_tsum (fun k ↦ ?_) b.summable).trans ?_)
  · rcases Nat.eq_zero_or_pos k with y|v
    · simp only [y,Nat.cast_zero,mul_zero,zero_mul,norm_zero]
      unfold cost
      positivity
    have l : ‖scaleAt q ^ (q*d*k)‖ * (k:ℝ) ≤ (1/4:ℝ)^k :=
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num :
        (1:ℝ) ≤ 2) (n:=d))).trans (tiny t e v)
    have u : ‖(Rotation.weight (q*d):ℂ) * Rotation.scale j‖ ≤ π := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Rotation.weight_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Rotation.weight_bound _)).trans
        (Inner.scale_bound _)
    rw [norm_mul,norm_mul (_ ^ _ * (k:ℂ)),norm_mul (_ ^ _),Complex.norm_natCast,cost,mul_left_comm]
    exact mul_le_mul l (mul_le_mul u (combined_bound _ _ v) (norm_nonneg _) Real.pi_pos.le)
      (by positivity) (by positivity)
  rw [b.tsum_eq]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by unfold cost; positivity)

end TracePair.Disk

end
end MandelbrotArea.Periods.RadialSum
