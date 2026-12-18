module

public import MandelbrotArea.RadialSumDeformPath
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
# A prime filter with a growing exact gap in its Laurent moments and a nonzero axis limit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Deform

open Susceptibility
open Lauricella (K)
open Rotation

open Product (axis)

public theorem inverse_vanish (t : q.Prime) (y : q ∣ n) (e : j+1 < q) (u : Inside a) :
    moment n (inverseMoment j) a 1 = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl|h
  · simp [moment]
  have b := e.trans_le (Nat.le_of_dvd h y)
  have l : boundary j n (argument a 1) = 0 := by
    refine Finset.sum_eq_zero fun p v ↦ ?_
    have d : j+1 < p*(n/p) := by rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors v)]
    rw [polar_support p d,mul_zero,mul_zero]
  have z := group_sum j n u (v:=1) norm_one
  rw [l,sub_zero] at z
  refine z.unique (hasSum_zero.congr_fun fun k ↦ ?_)
  rcases Nat.eq_zero_or_pos k with rfl|w
  · simp
  have v : combined j n k = 0 := by
    by_contra g
    exact e.not_ge (small_primes w g t y)
  rw [v,mul_zero,mul_zero]

@[expose] public def channelAt (q n : ℕ) (F : ℂ → ℂ) :=
  if q ∣ n then moment n F (radius q) 1 else 0

@[expose] public def test (q : ℕ) (F : ℂ → ℂ) :=
  (30/(π:ℂ)^2) * (q:ℂ)^2 * ∑' n, channelAt q n F

public theorem channel_zero (t : q.Prime) (m : ℤ) (b : -(q:ℤ) ≤ m) (h : 2*(m+1) < (q:ℤ))
    (n : ℕ) : channelAt q n (·^m) = 0 := by
  rw [channelAt]
  split
  next d =>
    have u := radius_inside t.pos
    cases m with
    | ofNat j =>
      simp only [Int.ofNat_eq_natCast,zpow_natCast] at h ⊢
      rcases Nat.eq_zero_or_pos n with rfl|v
      · simp [moment]
      have y := Nat.le_of_dvd v d
      exact positive_support u norm_one (by omega)
    | negSucc j =>
      cases j with
      | zero =>
        have c : (fun z : ℂ ↦ z ^ Int.negSucc 0) = (·⁻¹) := by ext1 z; simp
        rw [c,reciprocal n u norm_one]
      | succ j =>
        have c : (fun z : ℂ ↦ z ^ Int.negSucc (j+1)) = inverseMoment j := by
          funext z
          rw [inverseMoment,zpow_negSucc,inv_pow]
        rw [c,inverse_vanish t d (by omega) u]
  rfl

public theorem moment_gap (t : q.Prime) (m : ℤ) (b : -(q:ℤ) ≤ m) (h : 2*(m+1) < (q:ℤ)) :
    test q (·^m) = 0 := by
  simp only [test,channel_zero t m b h,tsum_zero,mul_zero]

public theorem axis_result (t : q.Prime) :
    test q axis = 2*((q:ℂ)^2 * amplitude (rotor q) (scaleAt q)) := by
  have y := radius_inside t.pos
  have w := (primitive t.pos).norm'_eq_one t.ne_zero
  have d : HasSum (fun n ↦ channelAt q n axis)
      ((π:ℂ)^2/15 * amplitude (rotor q) (scaleAt q)) := by
    refine (axis_evaluation y w).congr_fun fun n ↦ ?_
    simp only [channelAt,axis_moment n y w,(primitive t.pos).pow_eq_one_iff_dvd]
  rw [test,d.tsum_eq]
  have b : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

public theorem axis_limit :
    Tendsto (fun n ↦ test (prime n) axis) atTop
      (𝓝 (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w)) :=
  selected_tendsto.congr' (Eventually.of_forall fun n ↦ (axis_result (is_prime n)).symm)

public lemma nonzero_limit :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) ≠ 0 := by
  rw [unweighted_total,total_one]
  have h : 0 < volume.real Periods.attracting := by
    have t := sq_nonneg ‖Affine.Flow.charts‖
    rw [Affine.Flow.charts_norm] at t
    linarith [Real.pi_pos]
  exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr h.ne')

public theorem no_short_moments (s : ℕ → Finset ℤ) (c : ℕ → ℤ → ℂ)
    (h : ∀ᶠ n in atTop, ∀ m ∈ s n, -(prime n:ℤ) ≤ m ∧ 2*(m+1) < (prime n:ℤ)) :
    ¬Tendsto (fun n ↦ test (prime n) axis -
      ∑ m ∈ s n, c n m * test (prime n) (·^m)) atTop (𝓝 0) := by
  intro y
  refine nonzero_limit (tendsto_nhds_unique axis_limit (y.congr' ?_))
  filter_upwards [h] with n u
  rw [Finset.sum_eq_zero,sub_zero]
  intro m e
  rw [moment_gap (is_prime n) m (u m e).1 (u m e).2,mul_zero]

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
