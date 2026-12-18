module

public import MandelbrotArea.RadialSumDeformPositive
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
# One rational continuation for each integer Laurent moment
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

open LogMean.Post.Laurent (RationalOn Q)
variable {v : ℂ}

public lemma reciprocal_slice (p : ℕ) (h : ‖v‖ = 1) (t : Inside w) :
    slice p v (·⁻¹) w = slice p 1 (·⁻¹) w := by
  have d {V : ↑components} (U : ↑components) (b : ℂ) (u : Inside b) :
      Product.particle (·⁻¹) w U (extended V b) =
        (π:ℂ)*w*deriv (extended U) w * (extended U w)⁻¹ := by
    have e := (map_ne_zero (starRingEnd ℂ)).mpr (point_ne V u)
    rw [Product.particle,mul_inv]
    field_simp
  refine Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun V _ ↦ ?_
  rw [d (V:=V) U _ (t.turn h),d (V:=V) U _ (t.turn norm_one)]

public lemma reciprocal_mean (p : ℕ) (t : Inside a) (h : ‖v‖ = 1) :
    mean p (·⁻¹) a v = mean p (·⁻¹) a 1 :=
  Real.circleAverage_congr_sphere fun _ b ↦ reciprocal_slice p h
    (t.mul (inside (by simpa using b)))

public lemma reciprocal (n : ℕ) (t : Inside a) (h : ‖v‖ = 1) : moment n (·⁻¹) a v = 0 := by
  refine Finset.sum_eq_zero fun p e ↦ ?_
  have u := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp e).2)
    (Nat.dvd_of_mem_divisors e)) (divisor_pos e)
  have b : baseline p (·⁻¹) (a^p) = mean p (·⁻¹) (a^p) 1 := by
    refine (Real.circleAverage_congr_sphere (f₂:=fun _ ↦ mean p (·⁻¹) (a^p) 1)
      (fun _ x ↦ reciprocal_mean p (t.pow p) (by simpa using x))).trans
        (Real.circleAverage_const _ _ _)
  have y (i : ℕ) : ‖rotor (n/p)^i * v^p‖ = 1 := by rw [norm_mul,unit u,norm_pow,h,one_pow,one_mul]
  rw [b,kernel,RadialSum.average,Finset.sum_congr rfl (fun i _ ↦ reciprocal_mean p (t.pow p) (y i)),
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ (by exact_mod_cast u.ne'),
    sub_self,mul_zero]

@[expose] public def response : ℤ → ℂ → ℂ
  | .ofNat j => positiveValue j
  | .negSucc 0 => fun _ ↦ 0
  | .negSucc (j+1) => inverseValue j

public theorem all_moments (m : ℤ) (t : Inside a) (h : ‖v‖ = 1) :
    HasSum (fun n ↦ moment n (·^m) a v) (response m (argument a v)) := by
  cases m with
  | ofNat j =>
    simp only [Int.ofNat_eq_natCast,zpow_natCast]
    exact positive_evaluation j t h
  | negSucc j =>
    cases j with
    | zero =>
      have b : (fun z : ℂ ↦ z ^ Int.negSucc 0) = (·⁻¹) := by ext1 z; simp
      simp_rw [b,fun n ↦ reciprocal n t h]
      exact hasSum_zero
    | succ j =>
      have b : (fun z : ℂ ↦ z ^ Int.negSucc (j+1)) = inverseMoment j := by
        funext z
        rw [inverseMoment,zpow_negSucc,inv_pow]
      rw [b]
      exact inverse_evaluation j t h

public theorem rational_response (m : ℤ) :
    RationalOn domain (fun z ↦ response m z / (π:ℂ)) := by
  cases m with
  | ofNat j => exact positive_rational j
  | negSucc j =>
    cases j with
    | zero =>
      simp only [response,zero_div]
      exact RationalOn.const Q.zero_mem
    | succ j => exact inverse_rational j

public theorem analytic_response (m : ℤ) :
    AnalyticOnNhd ℂ (response m) domain :=
  unscaled (rational_response m)

public theorem response_one (m : ℤ) : response m 1 = Rotation.moment m := by
  have b := all_moments m one (v:=1) norm_one
  simp only [argument_one,norm_one,one_pow,Complex.ofReal_one,one_one] at b
  exact b.unique (Rotation.all_moments m)

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
