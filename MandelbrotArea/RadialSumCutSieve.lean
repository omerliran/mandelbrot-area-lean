module

public import MandelbrotArea.RadialSumCutProfile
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
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Prime sieve and absolute rearrangement for disk sections
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cut

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ} {r s M : ℝ}

@[expose] public def piece (q : ℕ) (r : ℝ) (x : ℕ × ℕ) : ℂ :=
  (if q ∣ x.1*x.2 then Rotation.coefficient x.1 x.2 / x.2 else 0) *
    (clipped x.1 (Deform.radius q ^ x.1) r:ℂ)

public theorem absolute (t : q.Prime) (r : ℝ) : Summable (piece q r) := by
  have y := area_sum.mul_of_nonneg hasSum_zeta_two.summable
    (fun _ ↦ measureReal_nonneg) (fun _ ↦ by dsimp; positivity)
  refine Summable.of_norm_bounded y fun ⟨p,d⟩ ↦ ?_
  rw [piece,norm_mul,mul_comm,Complex.norm_real,Real.norm_of_nonneg (clipped_nonneg _ _ _)]
  refine mul_le_mul (clipped_bound p ((radius_inside t.pos).pow p) r) ?_
    (norm_nonneg _) measureReal_nonneg
  split
  · rw [norm_div,Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right (coefficient_bound p d)
      (Nat.cast_nonneg _)).trans_eq (by rw [div_div,← sq])
  rw [norm_zero]
  positivity

public lemma divisor_eq (t : q.Prime) (n : ℕ) (h : 0 ≤ r) :
    channelAt q n (mark r) = ∑ p ∈ n.divisors, piece q r (p,n/p) := by
  rw [channelAt,Deform.moment,←Finset.sum_const_zero (s:=n.divisors) (M:=ℂ),
    ←Finset.sum_ite_irrel (p:=q ∣ n)]
  refine Finset.sum_congr rfl fun p e ↦ ?_
  have b := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp e).2)
    (Nat.dvd_of_mem_divisors e)) (divisor_pos e)
  have u := (radius_inside t.pos).pow p
  rw [one_pow,baseline_zero _ u h,sub_zero,kernel _ b u h,piece,
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors e)]
  split <;> ring

public theorem channel_sum (t : q.Prime) (h : 0 ≤ r) :
    HasSum (fun n ↦ channelAt q n (mark r)) (∑' x, piece q r x) := by
  refine ((absolute t r).hasSum.tsum_fiberwise (fun x : ℕ × ℕ ↦ x.1*x.2)).congr_fun
    fun n ↦ ?_
  let s := (fun y : ℕ × ℕ ↦ y.1*y.2) ⁻¹' {n}
  rw [tsum_subtype s (piece q r),divisor_eq t n h]
  by_cases d : n = 0
  · have y : s.indicator (piece q r) = fun _ ↦ 0 := by
      ext1 x
      by_cases l : x ∈ s
      · rw [Set.indicator_of_mem l]
        obtain ⟨p,m⟩ := x
        have b : p*m = n := l
        rcases Nat.mul_eq_zero.mp (b.trans d) with rfl|rfl
        · simp [piece,clipped_zero]
        simp [piece]
      exact Set.indicator_of_notMem l _
    rw [y,tsum_zero,d]
    simp
  rw [tsum_eq_sum (s:=n.divisorsAntidiagonal)]
  · rw [← Nat.sum_divisorsAntidiagonal (fun p d ↦ piece q r (p,d))]
    refine Finset.sum_congr rfl fun i e ↦ ?_
    exact (Set.indicator_of_mem (s:=s) (Nat.mem_divisorsAntidiagonal.mp e).1 _).symm
  intro i e
  exact Set.indicator_of_notMem (s:=s) (fun y ↦ e (Nat.mem_divisorsAntidiagonal.mpr ⟨y,d⟩)) _

public theorem signal_summable (t : q.Prime) (h : 0 ≤ r) :
    Summable fun n ↦ (channelAt q n (kernelLog r)).im :=
  Jump.signal_summable (jump h) t (channel_sum t h).summable

@[expose] public def weight (q p : ℕ) : ℝ := if q ∣ p then 2*(q:ℝ)^2 else -2

public lemma period_sum (t : q.Prime) (r : ℝ) (p : ℕ) :
    HasSum (fun d ↦ piece q r (p,d))
      ((multiplier p (rotor q) * ((π:ℂ)^2/15)) *
        (clipped p (Deform.radius q^p) r:ℂ)) := by
  rcases Nat.eq_zero_or_pos p with rfl|u
  · simp [piece,clipped_zero]
  refine ((rotated_sum u (rotor q)).mul_right _).congr_fun fun d ↦ ?_
  simp only [piece,(primitive t.pos).pow_eq_one_iff_dvd]

public theorem branch_sum (t : q.Prime) (h : 0 ≤ r) :
    HasSum (fun p ↦ weight q p * clipped p (Deform.radius q ^ p) r)
      (Jump.signal q (kernelLog r)) := by
  have y := (absolute t r).hasSum.prod_fiberwise (period_sum t r)
  apply Complex.hasSum_ofReal.mp
  rw [Jump.signal_eq (jump h) t,Deform.test,(channel_sum t h).tsum_eq]
  refine (y.mul_left _).congr_fun fun p ↦ ?_
  rw [weight,prime_multiplier t (primitive t.pos)]
  have e : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have d : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  split <;> push_cast <;> field_simp <;> ring

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum
