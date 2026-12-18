module

public import MandelbrotArea.RadialSumRotationSupport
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
# An exact finite cutoff for inverse moments of the weighted pairs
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

@[expose] public def group (F : ℂ → ℂ) (n : ℕ) :=
  ∑ p ∈ n.divisors, contribution F (p,n/p)

@[expose] public def boundary (j n : ℕ) :=
  ∑ p ∈ n.divisors, coefficient p (n/p) * (scale j * polar j p (n/p))

public theorem group_sum (j n : ℕ) :
    HasSum (fun k : ℕ ↦ (weight n:ℂ) * scale j * k * combined j n k)
      (group (inverseMoment j) n - boundary j n) := by
  have d (p : ℕ) (e : p ∈ n.divisors) : 0 < n/p :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp e).2)
      (Nat.dvd_of_mem_divisors e)) (divisor_pos e)
  have h (p : ℕ) (e : p ∈ n.divisors) :=
    (inverse_series j p (d p e)).mul_left (coefficient p (n/p))
  rw [group,boundary,← Finset.sum_sub_distrib]
  have u (p : ℕ) (e : p ∈ n.divisors) :
      contribution (inverseMoment j) (p,n/p) - coefficient p (n/p) * (scale j * polar j p (n/p)) =
        coefficient p (n/p) * (kernel p (n/p) (inverseMoment j) - scale j * polar j p (n/p)) := by
    rw [contribution,mul_sub]
  rw [Finset.sum_congr rfl u]
  refine (hasSum_sum h).congr_fun fun k ↦ ?_
  rw [combined,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p e ↦ ?_
  have v : (↑(n/p):ℂ) ≠ 0 := by exact_mod_cast (d p e).ne'
  rw [coupled,coefficient,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors e),Nat.cast_mul]
  field_simp

public lemma boundary_support (h : j+1 < n) : boundary j n = 0 := by
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases e : p = 1
  · rw [e,Nat.div_one,polar_support h,mul_zero,mul_zero]
  rw [polar_zero e,mul_zero,mul_zero]

public theorem inverse_support (h : cutoff j < n) :
    group (inverseMoment j) n = 0 := by
  have b : j+1 < n := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)) h
  have y := group_sum j n
  rw [boundary_support b,sub_zero] at y
  refine y.unique (hasSum_zero.congr_fun fun k ↦ ?_)
  rcases Nat.eq_zero_or_pos k with rfl|e
  · simp
  rw [finite e h,mul_zero]

public theorem finitely_many (j : ℕ) :
    HasSum (group (inverseMoment j))
      (∑ n ∈ Finset.range (cutoff j+1), group (inverseMoment j) n) :=
  hasSum_sum_of_ne_finset_zero fun _ e ↦
    inverse_support (Nat.lt_of_succ_le (Nat.not_lt.mp (mt Finset.mem_range.mpr e)))

public theorem group_area :
    HasSum (group Product.axis) ((π:ℂ)^2/15 * (volume.real Periods.attracting:ℂ)) := by
  refine (attracting.tsum_fiberwise (fun t : ℕ × ℕ ↦ t.1*t.2)).congr_fun fun n ↦ ?_
  let s := (fun y : ℕ × ℕ ↦ y.1*y.2) ⁻¹' {n}
  rw [tsum_subtype s (contribution Product.axis)]
  by_cases d : n = 0
  · have y : s.indicator (contribution Product.axis) = fun _ ↦ 0 := by
      ext1 t
      by_cases l : t ∈ s
      · rw [Set.indicator_of_mem l]
        obtain ⟨p,m⟩ := t
        have b : p*m = n := l
        rw [contribution_axis]
        rcases Nat.mul_eq_zero.mp (b.trans d) with rfl|rfl
        · simp [Moving.integral]
        simp
      exact Set.indicator_of_notMem l _
    rw [y,tsum_zero,d]
    simp [group]
  rw [tsum_eq_sum (s:=n.divisorsAntidiagonal)]
  · rw [group,← Nat.sum_divisorsAntidiagonal (fun p d ↦ contribution Product.axis (p,d))]
    refine Finset.sum_congr rfl fun i h ↦ ?_
    exact (Set.indicator_of_mem (s:=s) (Nat.mem_divisorsAntidiagonal.mp h).1 _).symm
  intro i h
  exact Set.indicator_of_notMem (s:=s) (fun e ↦ h (Nat.mem_divisorsAntidiagonal.mpr ⟨e,d⟩)) _

public theorem group_unweighted :
    HasSum (fun n ↦ (-30/(π:ℂ)^2)*group Product.axis n)
      (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) := by
  rw [← (attracting.mul_left (-30/(π:ℂ)^2)).unique unweighted]
  exact group_area.mul_left _

public lemma first_boundary : boundary 0 1 = 4*π := by
  rw [boundary,Nat.divisors_one,Finset.sum_singleton,Nat.div_one,coefficient,
    Nat.mul_one,weight_one,unitary,ite_eq_left (by decide),LogMean.mu,polar,shift,
    ite_eq_left rfl,principal]
  norm_num [selected,energy,main_coeff,scale,map_ofNat]
  ring

public theorem inverse_square :
    HasSum (group (inverseMoment 0)) (32*(π:ℂ)/9) := by
  have y := group_sum 0 1
  rw [first_boundary] at y
  have a := (hasSum_coe_mul_geometric_of_norm_lt_one (r:=(1/4:ℂ)) (by norm_num)).mul_left (-(π:ℂ))
  have b : group (inverseMoment 0) 1 - 4*π = -(π:ℂ) * (1/4/(1-1/4)^2) := by
    refine y.unique (a.congr_fun fun k ↦ ?_)
    rcases Nat.eq_zero_or_pos k with rfl|t
    · simp
    rw [weight_one,scale,first_combined t,ite_eq_left rfl]
    push_cast
    ring
  have c : group (inverseMoment 0) 1 = 32*(π:ℂ)/9 := by linear_combination b
  refine (hasSum_ite_eq 1 (32*(π:ℂ)/9)).congr_fun fun n ↦ ?_
  rcases lt_trichotomy n 1 with e|rfl|e
  · simp [show n = 0 by omega,group]
  · exact c
  rw [inverse_support (show cutoff 0 < n by simpa [cutoff] using e),ite_eq_right e.ne']

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
