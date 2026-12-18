module

public import MandelbrotArea.RadialSumRotationCentering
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
# Finite evaluation of the Laurent moments and the remaining positive ray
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

open Real (circleAverage)

public lemma reciprocal_slice (p : ℕ) (h : ‖a‖ = 1) (t : ‖w‖ = 1) :
    slice p a (·⁻¹) w = slice p 1 (·⁻¹) w := by
  have d {V : ↑components} (U : ↑components) (b : ℂ) (u : ‖b‖ = 1) :
      Product.particle (·⁻¹) w U (extended V b) =
        (π:ℂ)*w*deriv (extended U) w * (extended U w)⁻¹ := by
    have e := (map_ne_zero (starRingEnd ℂ)).mpr (point_ne V u)
    rw [Product.particle,mul_inv]
    field_simp
  refine Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun V _ ↦ ?_
  rw [d (V:=V) U _ (by rw [norm_mul,h,t,one_mul]),d (V:=V) U _ (by rw [one_mul,t])]

public lemma reciprocal_mean (p : ℕ) (h : ‖a‖ = 1) :
    mean p (·⁻¹) a = mean p (·⁻¹) 1 :=
  Real.circleAverage_congr_sphere fun _ t ↦ reciprocal_slice p h (by simpa using t)

public lemma reciprocal (n : ℕ) : centered (·⁻¹) n = 0 := by
  refine Finset.sum_eq_zero fun p e ↦ ?_
  have t := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp e).2)
    (Nat.dvd_of_mem_divisors e)) (divisor_pos e)
  have h : baseline p (·⁻¹) = mean p (·⁻¹) 1 := by
    refine (Real.circleAverage_congr_sphere (f₂:=fun _ ↦ mean p (·⁻¹) 1)
      (fun _ a ↦ reciprocal_mean p (by simpa using a))).trans (Real.circleAverage_const _ _ _)
  rw [h,kernel,RadialSum.average,Finset.sum_congr rfl (fun i _ ↦ reciprocal_mean p (unit t i)),
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ (by exact_mod_cast t.ne'),
    sub_self,mul_zero]

@[expose] public def moment : ℤ → ℂ
  | .ofNat j => positiveValue j
  | .negSucc 0 => 0
  | .negSucc (j+1) => inverseValue j

public theorem all_moments (m : ℤ) : HasSum (centered (·^m)) (moment m) := by
  cases m with
  | ofNat j =>
    simp only [Int.ofNat_eq_natCast,zpow_natCast]
    rw [centered_eq (fun p ↦ positive_base p j)]
    exact positive_evaluation j
  | negSucc j =>
    cases j with
    | zero =>
      have a : (fun z : ℂ ↦ z ^ Int.negSucc 0) = (·⁻¹) := by ext1 z; simp
      rw [a,funext reciprocal]
      exact hasSum_zero
    | succ j =>
      have a : (fun z : ℂ ↦ z ^ Int.negSucc (j+1)) = inverseMoment j := by
        funext z
        rw [inverseMoment,zpow_negSucc,inv_pow]
      rw [a,centered_eq (fun p ↦ inverse_base p j)]
      exact inverse_evaluation j

public theorem rational_moment (m : ℤ) : ∃ r : ℚ, moment m = (r:ℂ)*π := by
  cases m with
  | ofNat j =>
    obtain ⟨r,e⟩ := positive_rational j
    exact ⟨r,(positive_evaluation j).unique e⟩
  | negSucc j =>
    cases j with
    | zero => exact ⟨0,by simp [moment]⟩
    | succ j =>
      obtain ⟨r,e⟩ := inverse_rational j
      exact ⟨r,(inverse_evaluation j).unique e⟩

public theorem selected_area :
    HasSum (centered Product.axis) ((π:ℂ)^2/15 * (volume.real Periods.attracting:ℂ)) := by
  rw [centered_eq axis_base]
  exact group_area

public theorem selected_unweighted :
    HasSum (fun n ↦ (-30/(π:ℂ)^2)*centered Product.axis n)
      (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) := by
  rw [centered_eq axis_base]
  exact group_unweighted

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
