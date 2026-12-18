module

public import MandelbrotArea.RadialSumExteriorResolvent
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
# A finite polynomial expression for each moment of all moving velocities
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Exterior

open Susceptibility
open Lauricella (K)

open scoped Classical

@[expose] public def slope (p j : ℕ) (w : ℂ) :=
  ∑ U ∈ Collar.block p, extended U w ^ j * deriv (extended U) w

@[expose] public def derivative (p j : ℕ) (w : ℂ) :=
  ∑ k ∈ Finset.range (2*j/p+1), (k:ℂ)*(Moving.term p j k:ℂ)*w^(k-1)

public theorem power_deriv (p j : ℕ) (w : ℂ) :
    HasDerivAt (Moving.power p j) (derivative p j w) w := by
  apply HasDerivAt.fun_sum
  intro k _
  have a := ((hasDerivAt_id' w).fun_pow k).const_mul (Moving.term p j k:ℂ)
  simpa only [mul_one,mul_left_comm (k:ℂ),mul_assoc] using a

public theorem derivative_eq (t : 0 < p) (l : ‖w‖ ≤ 1) (j : ℕ) :
    derivative p (j+1) w = (j+1:ℂ) * slope p j w := by
  have c (u : Node p) (_ : u ∈ Finset.univ) :=
    (at_circle u.val l).differentiableAt.hasDerivAt.fun_pow (j+1)
  have d : Moving.power p (j+1) =ᶠ[𝓝 w]
      (fun z ↦ ∑ u : Node p, extended u.val z ^ (j+1)) :=
    (Moving.near_power t l).mono fun _ h ↦ h _
  refine ((power_deriv p (j+1) w).unique
    ((HasDerivAt.fun_sum c).congr_of_eventuallyEq d)).trans ?_
  rw [slope,← Finset.sum_attach (Collar.block p),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.cast_succ,Nat.add_sub_cancel,mul_assoc]

public theorem zero_slope (p j : ℕ) (l : ‖w‖ ≤ 1) (e : 2*(j+1) < p) :
    slope p j w = 0 := by
  have y := derivative_eq (show 0 < p by omega) l j
  rw [derivative,Nat.div_eq_of_lt e,zero_add,Finset.sum_range_one,Nat.cast_zero,zero_mul,
    zero_mul] at y
  exact (mul_eq_zero.mp y.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero j)

public theorem empty : Collar.block 0 = ∅ := by
  ext U
  simp [Collar.mem_block,(period_pos U).ne']

public lemma derivative_bound (t : 0 < p) (l : ‖w‖ ≤ 1) (v : 0 < j) :
    ‖derivative p j w‖ ≤ (2*j/p+1:ℕ) * ((j:ℝ) * 2^j) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range (2*j/p+1), (j:ℝ) * 2^j := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow]
      refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) l)).trans ?_
      by_cases h : k = 0
      · simp [h]
      rw [← one_mul ((k:ℝ) * _),← mul_assoc]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast t : (1:ℝ) ≤ p) (Nat.cast_nonneg k))
          (norm_nonneg _)).trans (coarse t (Nat.pos_of_ne_zero h) v)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

public theorem slope_bound (p j : ℕ) (l : ‖w‖ ≤ 1) :
    ‖slope p j w‖ ≤ (2*(j+1)+1:ℕ) * (2:ℝ)^(j+1) := by
  rcases p with _|p
  · simp [slope,empty]; positivity
  have t := derivative_bound (Nat.succ_pos p) l (Nat.succ_pos j)
  rw [derivative_eq (Nat.succ_pos p) l j,norm_mul,← Nat.cast_succ,Complex.norm_natCast] at t
  refine le_of_mul_le_mul_left (t.trans ?_) (show 0 < ((j+1:ℕ):ℝ) by positivity)
  rw [mul_left_comm]
  gcongr
  exact Nat.div_le_self _ _

@[expose] public def level (j : ℕ) := 2*(j+1)+1

@[expose] public def velocity (j : ℕ) (w : ℂ) :=
  ∑ p ∈ Finset.range (level j), slope p j w

public theorem stabilizes (l : ‖w‖ ≤ 1) (h : level j ≤ n) :
    ∑ p ∈ Finset.range n, slope p j w = velocity j w := by
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro p _ e
  simp only [Finset.mem_range,not_lt,level] at e
  exact zero_slope _ _ l e

public theorem velocity_eq (j : ℕ) (l : ‖w‖ ≤ 1) :
    velocity j w =
      ∑ p ∈ Finset.range (level j), derivative p (j+1) w / (j+1:ℂ) := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases p with _|p
  · simp [slope,empty,derivative]
  rw [derivative_eq (Nat.succ_pos p) l j,mul_div_cancel_left₀ _ (by exact_mod_cast Nat.succ_ne_zero j)]

public lemma weight_bound (j : ℕ) (l : ‖w‖ ≤ 1) :
    ∑ p ∈ Finset.range (level j), ‖slope p j w‖ ≤ 9*((j:ℝ)+1)^2 * 2^(j+1) := by
  calc
    _ ≤ ∑ _p ∈ Finset.range (level j), (level j:ℝ)*2^(j+1) :=
      Finset.sum_le_sum fun p _ ↦ slope_bound _ _ l
    _ = (level j:ℝ)^2 * 2^(j+1) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,sq]
    _ ≤ _ := by
      rw [show 9*((j:ℝ)+1)^2 = (3*(j+1:ℝ))^2 by ring]
      gcongr
      unfold level
      push_cast
      linarith

public theorem velocity_bound (j : ℕ) (l : ‖w‖ ≤ 1) :
    ‖velocity j w‖ ≤ 9*((j:ℝ)+1)^2 * 2^(j+1) :=
  (norm_sum_le _ _).trans (weight_bound _ l)

end TracePair.Exterior

end
end MandelbrotArea.Periods.RadialSum
